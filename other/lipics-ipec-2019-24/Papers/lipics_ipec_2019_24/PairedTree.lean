module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Rosenthal, "Beating Treewidth for
   Average-Case Subgraph Isomorphism", lipics-ipec-2019-24, DOI:
   https://doi.org/10.4230/LIPIcs.IPEC.2019.24. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_ipec_2019_24.UnionCircuit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6.2 (Part 7): Paired-Tree Operations for Lemma 6.15

This module defines `ValidPairedLeaf`, `ValidPairedTree` (parameterized by `exactFrom : ℕ`),
and proves the depth, wire-count, evaluation, validity, and error-probability lemmas for the
building blocks of **Lemma 6.15**:

1. `maskPairInitCircuit` (initial root masking at `d = 0`),
2. `matchPairDetCircuit` (deterministic level-by-level matching of children),
3. `RandAC0.hashGenChildren` (hashing children of a `genTreeBits` tree),
4. `RandAC0.mapGenAtDepth_validPaired_failProb_le` (parallel depth-`d` lifting for both top-down
   and bottom-up phases).
-/

open SimpleGraph
open Cslib.Circuits
open Cslib.Circuits.Boolean
open scoped BigOperators

namespace Papers.lipics_ipec_2019_24

public section

variable {V : Type*} [Fintype V] [DecidableEq V]

section PairedTreeOps

/-- Extract the first subtree from a concatenated pair `Fin (l₁ + l₂) → Bool`. -/
@[expose] def pairFst {l₁ l₂ : ℕ} (u : Fin (l₁ + l₂) → Bool) : Fin l₁ → Bool :=
  fun i => u (Fin.castAdd l₂ i)

/-- Extract the second subtree from a concatenated pair `Fin (l₁ + l₂) → Bool`. -/
@[expose] def pairSnd {l₁ l₂ : ℕ} (u : Fin (l₁ + l₂) → Bool) : Fin l₂ → Bool :=
  fun j => u (Fin.natAdd l₁ j)

/-- Leaf validity of a paired subtree `(u₁, u₂)` at partial assignment `ρ`:
- If bit `0` is `true`, then `u₁` is a valid `H`-subtree, `u₂` is a valid `H'`-subtree, and
  `u₂ 0 = true`.
- If bit `0` is `false`, then ALL bits of `u` are `false` and `¬ ExtendsTo X (H ⊔ H') ρ`. -/
@[expose] def ValidPairedLeaf {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ThresholdWeighting G} {n : ℕ} (X : HostGraph G Δ n) (H H' : G.Subgraph)
    (w : ℕ) (ρ : PartialAssign Δ n) (rem₁ rem₂ : List V) (tail₁ tail₂ : List ℕ)
    (u : Fin (treeBits w tail₁ + treeBits w tail₂) → Bool) : Prop :=
  if u ⟨0, Nat.add_pos_left (treeBits_pos w tail₁) _⟩ = true then
    ValidSubtree X H w ρ rem₁ tail₁ (pairFst u) ∧
    ValidSubtree X H' w ρ rem₂ tail₂ (pairSnd u) ∧
    pairSnd u ⟨0, treeBits_pos w tail₂⟩ = true
  else
    (∀ idx, u idx = false) ∧ ¬ ExtendsTo X (H ⊔ H') ρ

lemma validPairedLeaf_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ThresholdWeighting G} {n : ℕ} (X : HostGraph G Δ n) (H H' : G.Subgraph)
    (w : ℕ) (ρ : PartialAssign Δ n) (rem₁ rem₂ : List V) (tail₁ tail₂ : List ℕ)
    (u : Fin (treeBits w tail₁ + treeBits w tail₂) → Bool) :
    ValidPairedLeaf X H H' w ρ rem₁ rem₂ tail₁ tail₂ u ↔
      (if u ⟨0, Nat.add_pos_left (treeBits_pos w tail₁) _⟩ = true then
        ValidSubtree X H w ρ rem₁ tail₁ (pairFst u) ∧
        ValidSubtree X H' w ρ rem₂ tail₂ (pairSnd u) ∧
        pairSnd u ⟨0, treeBits_pos w tail₂⟩ = true
      else (∀ idx, u idx = false) ∧ ¬ ExtendsTo X (H ⊔ H') ρ) :=
  Iff.rfl

lemma validPairedLeaf_genOK {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ThresholdWeighting G} {n : ℕ} {X : HostGraph G Δ n} {H H' : G.Subgraph}
    {w : ℕ} {ρ : PartialAssign Δ n} {rem₁ rem₂ : List V} {tail₁ tail₂ : List ℕ}
    {u : Fin (treeBits w tail₁ + treeBits w tail₂) → Bool}
    (hv : ValidPairedLeaf X H H' w ρ rem₁ rem₂ tail₁ tail₂ u) :
    GenTreeOK w (treeBits w tail₁ + treeBits w tail₂)
      (Nat.add_pos_left (treeBits_pos w tail₁) _) [] u := by
  intro h0 idx
  dsimp only [ValidPairedLeaf] at hv
  rw [ite_eq_right_iff.mpr fun h => (Bool.noConfusion (h.symm.trans h0))] at hv
  exact hv.1 idx

/-- Root word of a paired tree of top shape `bsTop`: `treeRootWord (pairFst t)` at leaves
(`bsTop = []`) and `genRootWord t` at internal nodes (`bsTop = _ :: _`). -/
@[expose] def pairedRootWord {w : ℕ} {tail₁ tail₂ : List ℕ} :
    {bsTop : List ℕ} → (Fin (genTreeBits w (treeBits w tail₁ + treeBits w tail₂) bsTop) → Bool) →
    Word w
  | [], t => treeRootWord (pairFst t)
  | _ :: _, t => genRootWord t

lemma pairedRootWord_bit0 {w : ℕ} {tail₁ tail₂ : List ℕ} {bsTop : List ℕ}
    (t : Fin (genTreeBits w (treeBits w tail₁ + treeBits w tail₂) bsTop) → Bool) :
    pairedRootWord t 0 =
      t ⟨0, genTreeBits_pos w _ (Nat.add_pos_left (treeBits_pos w tail₁) _) bsTop⟩ := by
  cases bsTop with
  | nil => cases tail₁ <;> rfl
  | cons _ _ => rfl

/-- Recursive validity of a paired tree of top shape `bsTop` along `remTop` (prefix of `A`),
with leaves carrying pairs for `(rem₁, tail₁)` and `(rem₂, tail₂)`.
The parameter `exactFrom : ℕ` indicates the depth from which the root bit is exact:
- `exactFrom = 0`: `rootBit = true ↔ ExtendsTo X (H ⊔ H') ρ` at the root AND all descendants!
- `exactFrom = k + 1`: at the root we only require `rootBit = false → ¬ ExtendsTo X (H ⊔ H') ρ`,
  and children satisfy `exactFrom = k`. -/
@[expose] def ValidPairedTree {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ThresholdWeighting G} {n : ℕ} (X : HostGraph G Δ n) (H H' : G.Subgraph)
    (w : ℕ) (rem₁ rem₂ : List V) (tail₁ tail₂ : List ℕ)
    (ρ : PartialAssign Δ n) :
    (exactFrom : ℕ) → (remTop : List V) → (bsTop : List ℕ) →
    (Fin (genTreeBits w (treeBits w tail₁ + treeBits w tail₂) bsTop) → Bool) → Prop
  | exactFrom, [], [], t =>
      ValidPairedLeaf X H H' w ρ rem₁ rem₂ tail₁ tail₂ t ∧
      (exactFrom = 0 →
        (t ⟨0, Nat.add_pos_left (treeBits_pos w tail₁) _⟩ = true ↔ ExtendsTo X (H ⊔ H') ρ))
  | exactFrom, v :: remTop', b :: bsTop', t =>
      GenTreeOK w (treeBits w tail₁ + treeBits w tail₂)
        (Nat.add_pos_left (treeBits_pos w tail₁) _) (b :: bsTop') t ∧
      (genRootWord t 0 = false → ¬ ExtendsTo X (H ⊔ H') ρ) ∧
      (exactFrom = 0 → (genRootWord t 0 = true ↔ ExtendsTo X (H ⊔ H') ρ)) ∧
      (∀ i : Fin b,
        genChild t i ⟨0, genTreeBits_pos w _ (Nat.add_pos_left (treeBits_pos w tail₁) _) bsTop'⟩ =
          true →
        ∃ x : Fin (partSize Δ n v),
          pairedRootWord (genChild t i) = encodeNatWord w x.val ∧
          ExtendsTo X H (Function.update ρ v (some x)) ∧
          ExtendsTo X H' (Function.update ρ v (some x)) ∧
          ValidPairedTree X H H' w rem₁ rem₂ tail₁ tail₂
            (Function.update ρ v (some x)) (exactFrom - 1) remTop' bsTop' (genChild t i)) ∧
      (∀ i₁ i₂ : Fin b,
        genChild t i₁ ⟨0, genTreeBits_pos w _ (Nat.add_pos_left (treeBits_pos w tail₁) _) bsTop'⟩ =
          true →
        genChild t i₂ ⟨0, genTreeBits_pos w _ (Nat.add_pos_left (treeBits_pos w tail₁) _) bsTop'⟩ =
          true →
        pairedRootWord (genChild t i₁) = pairedRootWord (genChild t i₂) → i₁ = i₂) ∧
      (∀ x : Fin (partSize Δ n v),
        ExtendsTo X (H ⊔ H') (Function.update ρ v (some x)) →
        ∃ i : Fin b,
          genChild t i ⟨0, genTreeBits_pos w _ (Nat.add_pos_left (treeBits_pos w tail₁) _) bsTop'⟩ =
            true ∧
          pairedRootWord (genChild t i) = encodeNatWord w x.val)
  | _, _, _, _ => False

/-- Deterministic initial mask circuit at `d = 0`: given `(t₁, t₂)` of widths `(l₁, l₂)` with
`0 < l₁, 0 < l₂`, masks all `l₁ + l₂` bits by `t₁ 0 && t₂ 0`. Depth `≤ 2`,
wire count `= 2 * (l₁ + l₂) + 2`. -/
def maskPairInitCircuit (l₁ l₂ : ℕ) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) :
    AC0Circuit (l₁ + l₂) (l₁ + l₂) :=
  let both : AC0Circuit (l₁ + l₂) 1 :=
    and2Circuit (Fin.castAdd l₂ ⟨0, hl₁⟩) (Fin.natAdd l₁ ⟨0, hl₂⟩)
  (maskBitsCircuit (l₁ + l₂)).comp (both.append (Circuit.wiring Unbounded.signature id))

lemma depth_maskPairInitCircuit_le (l₁ l₂ : ℕ) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) :
    (maskPairInitCircuit l₁ l₂ hl₁ hl₂).depth ≤ 2 := by
  dsimp only [maskPairInitCircuit]
  let both : AC0Circuit (l₁ + l₂) 1 :=
    and2Circuit (Fin.castAdd l₂ ⟨0, hl₁⟩) (Fin.natAdd l₁ ⟨0, hl₂⟩)
  let idW : AC0Circuit (l₁ + l₂) (l₁ + l₂) := Circuit.wiring Unbounded.signature id
  change ((maskBitsCircuit (l₁ + l₂)).comp (both.append idW)).depth ≤ 2
  refine (Circuit.depth_comp_le _ _).trans ?_
  have h1 := depth_maskBitsCircuit_le (l₁ + l₂)
  have h2 : (both.append idW).depth ≤ 1 := by
    refine (Circuit.depth_append_le _ _).trans (max_le ?_ ?_)
    · exact (depth_and2Circuit _ _).le
    · rw [show idW.depth = 0 from depth_wiring_eq_zero _]; omega
  omega

lemma wireCount_maskPairInitCircuit (l₁ l₂ : ℕ) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) :
    wireCount (maskPairInitCircuit l₁ l₂ hl₁ hl₂) = 2 * (l₁ + l₂) + 2 := by
  dsimp only [maskPairInitCircuit]
  rw [wireCount_comp, wireCount_maskBitsCircuit, wireCount_append, wireCount_and2Circuit,
    wireCount_wiring]
  omega

/-- Extract bit `c` of the root word from `treeBits w (b :: tail)`. -/
private def treeRootBitIdx (w b : ℕ) (tail : List ℕ) (c : Fin (w + 1)) :
    Fin (treeBits w (b :: tail)) :=
  Fin.castAdd (b * treeBits w tail) c

/-- Extract bit `k` of child `i` from `treeBits w (b :: tail)`. -/
private def treeChildBitIdx (w b : ℕ) (tail : List ℕ) (i : Fin b) (k : Fin (treeBits w tail)) :
    Fin (treeBits w (b :: tail)) :=
  Fin.natAdd (w + 1) (finProdFinEquiv (i, k))

/-- Extract bit `c` of subtree `i`'s root word from `treeBits w (b :: tail)`. -/
private def treeChildRootBitIdx (w b : ℕ) (tail : List ℕ) (i : Fin b) (c : Fin (w + 1)) :
    Fin (treeBits w (b :: tail)) :=
  let cSub : Fin (treeBits w tail) := match tail with
    | [] => (c : Fin (treeBits w []))
    | h :: t => (Fin.castAdd (h * treeBits w t) c : Fin (treeBits w (h :: t)))
  Fin.natAdd (w + 1) (finProdFinEquiv (i, cSub))

private lemma treeChild_root_eq_wire {w b : ℕ} {tail : List ℕ}
    (u : Fin (treeBits w (b :: tail)) → Bool) (i : Fin b) (c : Fin (w + 1)) :
    treeRootWord (treeChild u i) c = u (treeChildRootBitIdx w b tail i c) := by
  cases tail <;> rfl

/-- Deterministic single-level pair-matching circuit (`matchPairDetCircuit`):
Input: `(sub₁, sub₂)` of width `treeBits w (b₁ :: tail₁) + treeBits w (b₂ :: tail₂)`.
Output: a depth-1 `genTreeBits` tree of shape `[b₁]` with leaf width
`treeBits w tail₁ + treeBits w tail₂`:
- root word = `treeRootWord sub₁` (depth `0`, `0` wires),
- child `i : Fin b₁`: matches `treeChild sub₁ i` against `treeChild sub₂ j` (`j : Fin b₂`) using
  `eqNonNullWordCircuit w`; if matched to some `j`, outputs `(treeChild sub₁ i, treeChild sub₂ j)`,
  else all-false! Depth `≤ 6`, wire count `≤ 15 * b₁ * (b₂ + 1) * (s₁ + s₂)`. -/
private def matchPairRootW (w b₁ b₂ : ℕ) (tail₁ tail₂ : List ℕ) :
    AC0Circuit (treeBits w (b₁ :: tail₁) + treeBits w (b₂ :: tail₂)) (w + 1) :=
  Circuit.wiring Unbounded.signature fun c =>
    Fin.castAdd (treeBits w (b₂ :: tail₂)) (treeRootBitIdx w b₁ tail₁ c)

private def matchPairChild1Root (w b₁ b₂ : ℕ) (tail₁ tail₂ : List ℕ) (i : Fin b₁) :
    AC0Circuit (treeBits w (b₁ :: tail₁) + treeBits w (b₂ :: tail₂)) (w + 1) :=
  Circuit.wiring Unbounded.signature fun c =>
    Fin.castAdd (treeBits w (b₂ :: tail₂)) (treeChildRootBitIdx w b₁ tail₁ i c)

private def matchPairChild2Root (w b₁ b₂ : ℕ) (tail₁ tail₂ : List ℕ) (j : Fin b₂) :
    AC0Circuit (treeBits w (b₁ :: tail₁) + treeBits w (b₂ :: tail₂)) (w + 1) :=
  Circuit.wiring Unbounded.signature fun c =>
    Fin.natAdd (treeBits w (b₁ :: tail₁)) (treeChildRootBitIdx w b₂ tail₂ j c)

private def matchPairChild1W (w b₁ b₂ : ℕ) (tail₁ tail₂ : List ℕ) (i : Fin b₁) :
    AC0Circuit (treeBits w (b₁ :: tail₁) + treeBits w (b₂ :: tail₂)) (treeBits w tail₁) :=
  Circuit.wiring Unbounded.signature fun k =>
    Fin.castAdd (treeBits w (b₂ :: tail₂)) (treeChildBitIdx w b₁ tail₁ i k)

private def matchPairChild2W (w b₁ b₂ : ℕ) (tail₁ tail₂ : List ℕ) (j : Fin b₂) :
    AC0Circuit (treeBits w (b₁ :: tail₁) + treeBits w (b₂ :: tail₂)) (treeBits w tail₂) :=
  Circuit.wiring Unbounded.signature fun k =>
    Fin.natAdd (treeBits w (b₁ :: tail₁)) (treeChildBitIdx w b₂ tail₂ j k)

private def matchPairC (w b₁ b₂ : ℕ) (tail₁ tail₂ : List ℕ) (i : Fin b₁) :
    AC0Circuit (treeBits w (b₁ :: tail₁) + treeBits w (b₂ :: tail₂))
      (treeBits w tail₁ + treeBits w tail₂) :=
  let s₁ := treeBits w tail₁
  let s₂ := treeBits w tail₂
  let inBits := treeBits w (b₁ :: tail₁) + treeBits w (b₂ :: tail₂)
  let flags : AC0Circuit inBits b₂ :=
    Circuit.pi fun j : Fin b₂ =>
      (eqNonNullWordCircuit w).comp
        ((matchPairChild1Root w b₁ b₂ tail₁ tail₂ i).append
          (matchPairChild2Root w b₁ b₂ tail₁ tail₂ j))
  let stage1 : AC0Circuit inBits (b₂ + inBits) :=
    flags.append (Circuit.wiring Unbounded.signature id)
  let extBits := b₂ + inBits
  let matched : AC0Circuit extBits 1 := orCircuit fun j : Fin b₂ => Fin.castAdd inBits j
  let out₁ : AC0Circuit extBits s₁ :=
    (maskBitsCircuit s₁).comp
      (matched.append ((matchPairChild1W w b₁ b₂ tail₁ tail₂ i).comp
        (Circuit.wiring Unbounded.signature fun k => Fin.natAdd b₂ k)))
  let selFlags : AC0Circuit extBits b₂ :=
    Circuit.wiring Unbounded.signature fun j => Fin.castAdd inBits j
  let packed2 : AC0Circuit extBits (b₂ * s₂) :=
    stackCircuits fun j : Fin b₂ =>
      (matchPairChild2W w b₁ b₂ tail₁ tail₂ j).comp
        (Circuit.wiring Unbounded.signature fun k => Fin.natAdd b₂ k)
  let out₂ : AC0Circuit extBits s₂ :=
    (selectOrBitsCircuit b₂ s₂).comp (selFlags.append packed2)
  (out₁.append out₂).comp stage1

/-- **Deterministic Paired-Level Child Matching Circuit (`matchPairDetCircuit`)**:
For each pair branch `i : Fin b₁` of `sub₁`, checks whether its root word is non-null AND matches
some child `j : Fin b₂` of `sub₂` via
`eqNonNullWordCircuit w`; if matched to some `j`, outputs `(treeChild sub₁ i, treeChild sub₂ j)`,
else all-false! Depth `≤ 6`, wire count `≤ 15 * b₁ * (b₂ + 1) * (s₁ + s₂)`. -/
def matchPairDetCircuit (w b₁ b₂ : ℕ) (tail₁ tail₂ : List ℕ) :
    AC0Circuit (treeBits w (b₁ :: tail₁) + treeBits w (b₂ :: tail₂))
      (genTreeBits w (treeBits w tail₁ + treeBits w tail₂) [b₁]) :=
  (matchPairRootW w b₁ b₂ tail₁ tail₂).append
    (stackCircuits (matchPairC w b₁ b₂ tail₁ tail₂))

lemma depth_matchPairDetCircuit_le (w b₁ b₂ : ℕ) (tail₁ tail₂ : List ℕ) :
    (matchPairDetCircuit w b₁ b₂ tail₁ tail₂).depth ≤ 6 := by
  let s₁ := treeBits w tail₁
  let s₂ := treeBits w tail₂
  let inBits := treeBits w (b₁ :: tail₁) + treeBits w (b₂ :: tail₂)
  let extBits := b₂ + inBits
  change ((matchPairRootW w b₁ b₂ tail₁ tail₂).append
    (stackCircuits (matchPairC w b₁ b₂ tail₁ tail₂))).depth ≤ 6
  refine (Circuit.depth_append_le _ _).trans (max_le ?_ ?_)
  · rw [matchPairRootW, depth_wiring_eq_zero]; omega
  · refine depth_stackCircuits_le _ fun i => ?_
    dsimp only [matchPairC]
    refine (Circuit.depth_comp_le _ _).trans ?_
    have hd1 : ((Circuit.pi fun j : Fin b₂ =>
          (eqNonNullWordCircuit w).comp ((matchPairChild1Root w b₁ b₂ tail₁ tail₂ i).append
            (matchPairChild2Root w b₁ b₂ tail₁ tail₂ j))).append
        (Circuit.wiring Unbounded.signature (id : Fin inBits → Fin inBits))).depth ≤ 4 := by
      refine (Circuit.depth_append_le _ _).trans (max_le ?_ ?_)
      · refine Circuit.depth_pi_le _ fun j => ?_
        refine (Circuit.depth_comp_le _ _).trans ?_
        have h0 : ((matchPairChild1Root w b₁ b₂ tail₁ tail₂ i).append
            (matchPairChild2Root w b₁ b₂ tail₁ tail₂ j)).depth ≤ 0 :=
          (Circuit.depth_append_le _ _).trans
            (max_le (depth_wiring_eq_zero _).le (depth_wiring_eq_zero _).le)
        have heq := depth_eqNonNullWordCircuit_le w
        omega
      · rw [depth_wiring_eq_zero]; omega
    let matched : AC0Circuit extBits 1 := orCircuit fun j : Fin b₂ => Fin.castAdd inBits j
    let shiftW : AC0Circuit extBits inBits :=
      Circuit.wiring Unbounded.signature fun k => Fin.natAdd b₂ k
    let out₁ : AC0Circuit extBits s₁ :=
      (maskBitsCircuit s₁).comp
        (matched.append ((matchPairChild1W w b₁ b₂ tail₁ tail₂ i).comp shiftW))
    let selFlags : AC0Circuit extBits b₂ :=
      Circuit.wiring Unbounded.signature fun j => Fin.castAdd inBits j
    let packed2 : AC0Circuit extBits (b₂ * s₂) :=
      stackCircuits fun j : Fin b₂ => (matchPairChild2W w b₁ b₂ tail₁ tail₂ j).comp shiftW
    let out₂ : AC0Circuit extBits s₂ :=
      (selectOrBitsCircuit b₂ s₂).comp (selFlags.append packed2)
    have hd2 : (out₁.append out₂).depth ≤ 2 := by
      refine (Circuit.depth_append_le _ _).trans (max_le ?_ ?_)
      · dsimp only [out₁]
        refine (Circuit.depth_comp_le _ _).trans ?_
        have hm := depth_maskBitsCircuit_le s₁
        have ha : (matched.append
            ((matchPairChild1W w b₁ b₂ tail₁ tail₂ i).comp shiftW)).depth ≤ 1 := by
          refine (Circuit.depth_append_le _ _).trans (max_le (depth_orCircuit _).le ?_)
          refine (Circuit.depth_comp_le _ _).trans ?_
          rw [show (matchPairChild1W w b₁ b₂ tail₁ tail₂ i).depth = 0 from by
                dsimp only [matchPairChild1W]; exact depth_wiring_eq_zero _,
            show shiftW.depth = 0 from depth_wiring_eq_zero _]
          omega
        omega
      · dsimp only [out₂]
        refine (Circuit.depth_comp_le _ _).trans ?_
        have hs := depth_selectOrBitsCircuit_le b₂ s₂
        have ha : (selFlags.append packed2).depth ≤ 0 := by
          refine (Circuit.depth_append_le _ _).trans
            (max_le (show selFlags.depth ≤ 0 from (depth_wiring_eq_zero _).le) ?_)
          dsimp only [packed2]
          refine depth_stackCircuits_le _ fun j => ?_
          refine (Circuit.depth_comp_le _ _).trans ?_
          rw [show (matchPairChild2W w b₁ b₂ tail₁ tail₂ j).depth = 0 from by
                dsimp only [matchPairChild2W]; exact depth_wiring_eq_zero _,
            show shiftW.depth = 0 from depth_wiring_eq_zero _]
        omega
    dsimp only [out₁, out₂, matched, selFlags, packed2, shiftW, s₁, s₂, inBits] at hd2
    omega

lemma wireCount_matchPairDetCircuit_le (w b₁ b₂ : ℕ) (tail₁ tail₂ : List ℕ) :
    wireCount (matchPairDetCircuit w b₁ b₂ tail₁ tail₂) ≤
      15 * b₁ * (b₂ + 1) * (treeBits w tail₁ + treeBits w tail₂) := by
  let s₁ := treeBits w tail₁
  let s₂ := treeBits w tail₂
  change wireCount ((matchPairRootW w b₁ b₂ tail₁ tail₂).append
    (stackCircuits (matchPairC w b₁ b₂ tail₁ tail₂))) ≤ _
  rw [wireCount_append, show wireCount (matchPairRootW w b₁ b₂ tail₁ tail₂) = 0 from by
      dsimp only [matchPairRootW]; exact wireCount_wiring _,
    Nat.zero_add, wireCount_stackCircuits]
  have hw_le : w + 1 ≤ s₁ + s₂ := by
    have : w + 1 ≤ s₁ := by cases tail₁ <;> simp [s₁]
    omega
  have hpos : 1 ≤ s₁ + s₂ := Nat.add_pos_left (treeBits_pos w tail₁) _
  have hper : ∀ i : Fin b₁,
      wireCount (matchPairC w b₁ b₂ tail₁ tail₂ i) ≤ 15 * (b₂ + 1) * (s₁ + s₂) := fun i => by
    dsimp only [matchPairC]
    simp only [wireCount_comp, wireCount_append, wireCount_wiring, wireCount_pi,
      wireCount_maskBitsCircuit, wireCount_orCircuit, wireCount_selectOrBitsCircuit,
      wireCount_stackCircuits, show wireCount (matchPairChild1W w b₁ b₂ tail₁ tail₂ i) = 0 from by
        dsimp only [matchPairChild1W]; exact wireCount_wiring _,
      add_zero, zero_add]
    have hfl : ∑ j : Fin b₂,
        (wireCount (matchPairChild1Root w b₁ b₂ tail₁ tail₂ i) +
          wireCount (matchPairChild2Root w b₁ b₂ tail₁ tail₂ j) +
          wireCount (eqNonNullWordCircuit w)) ≤
        b₂ * (10 * (w + 1)) := by
      calc ∑ j : Fin b₂, _
          ≤ ∑ _j : Fin b₂, (10 * (w + 1)) := Finset.sum_le_sum fun j _ => by
            simp only [show wireCount (matchPairChild1Root w b₁ b₂ tail₁ tail₂ i) = 0 from by
                dsimp only [matchPairChild1Root]; exact wireCount_wiring _,
              show wireCount (matchPairChild2Root w b₁ b₂ tail₁ tail₂ j) = 0 from by
                dsimp only [matchPairChild2Root]; exact wireCount_wiring _, zero_add]
            exact wireCount_eqNonNullWordCircuit_le w
        _ = b₂ * (10 * (w + 1)) := by simp
    have hst : ∑ j : Fin b₂, wireCount (matchPairChild2W w b₁ b₂ tail₁ tail₂ j) = 0 := by
      simp [matchPairChild2W, wireCount_wiring]
    rw [hst]
    have h1 : b₂ * (10 * (w + 1)) ≤ 10 * b₂ * (s₁ + s₂) := by nlinarith only [hw_le]
    have h2 : b₂ ≤ b₂ * (s₁ + s₂) := by nlinarith only [hpos]
    have h3 : 3 * b₂ * s₂ ≤ 3 * b₂ * (s₁ + s₂) := by nlinarith only
    have h4 : 2 * s₁ ≤ 2 * (s₁ + s₂) := by omega
    nlinarith only [hfl, h1, h2, h3, h4]
  calc ∑ i : Fin b₁, wireCount (matchPairC w b₁ b₂ tail₁ tail₂ i)
      ≤ ∑ _i : Fin b₁, (15 * (b₂ + 1) * (s₁ + s₂)) := Finset.sum_le_sum fun i _ => hper i
    _ = 15 * b₁ * (b₂ + 1) * (s₁ + s₂) := by simp; ring

lemma genTreeBits_cons_eq (w leafBits l : ℕ) (bs : List ℕ) :
    w + 1 + l * genTreeBits w leafBits bs = genTreeBits w leafBits (l :: bs) := rfl

lemma genTreeBits_hash_eq (w leafBits m r : ℕ) (bs : List ℕ) :
    w + 1 + (m * hashBuckets r) * genTreeBits w leafBits bs =
      genTreeBits w leafBits ((m * hashBuckets r) :: bs) := rfl

/-- Hash the `l` children of a `genTreeBits w leafBits (l :: bs)` node down to `m * hashBuckets r`
children (exact analogue of `RandAC0.hashChildren` for arbitrary `leafBits > 0`). Depth `≤ 6`. -/
noncomputable def RandAC0.hashGenChildren (w leafBits l m r : ℕ) (bs : List ℕ)
    (hl : 0 < leafBits) (hm : 0 < m) (hr : 1 ≤ r) :
    RandAC0 (genTreeBits w leafBits (l :: bs))
      (genTreeBits w leafBits ((m * hashBuckets r) :: bs)) :=
  let sub := genTreeBits w leafBits bs
  have hsub : 1 ≤ sub := genTreeBits_pos w leafBits hl bs
  have hsub_eq : sub - 1 + 1 = sub := Nat.sub_add_cancel hsub
  let rootW : AC0Circuit (w + 1 + l * sub) (w + 1) :=
    Circuit.wiring Unbounded.signature fun c => Fin.castAdd (l * sub) c
  let extractKids : AC0Circuit (w + 1 + l * sub) (l * (sub - 1 + 1)) :=
    Circuit.wiring Unbounded.signature fun idx =>
      Fin.natAdd (w + 1) (Fin.cast (by rw [hsub_eq]) idx)
  { Ω := (Fin l → Fin m) × (Fin r → Fin l → Fin (hashBuckets r))
    μ := hashDist l m r hm hr
    circ := fun hg =>
      let hashed : AC0Circuit (w + 1 + l * sub) ((m * hashBuckets r) * sub) :=
        castCircuit rfl (by rw [hsub_eq])
          ((hashCircuit l m (sub - 1) r hg.1 hg.2).comp extractKids)
      castCircuit (genTreeBits_cons_eq w leafBits l bs)
        (genTreeBits_hash_eq w leafBits m r bs) (rootW.append hashed) }

lemma RandAC0.hashGenChildren_depth_le (w leafBits l m r : ℕ) (bs : List ℕ)
    (hl : 0 < leafBits) (hm : 0 < m) (hr : 1 ≤ r)
    (ω : (RandAC0.hashGenChildren w leafBits l m r bs hl hm hr).Ω) :
    ((RandAC0.hashGenChildren w leafBits l m r bs hl hm hr).circ ω).depth ≤ 6 := by
  dsimp only [RandAC0.hashGenChildren]
  rw [depth_castCircuit]
  refine (Circuit.depth_append_le _ _).trans (max_le ?_ ?_)
  · rw [depth_wiring_eq_zero]; omega
  · rw [depth_castCircuit]
    refine (Circuit.depth_comp_le _ _).trans ?_
    rw [depth_wiring_eq_zero, Nat.add_zero]
    exact depth_hashCircuit_le _ _ _ _ _ _

lemma RandAC0.hashGenChildren_wireCount_le (w leafBits l m r : ℕ) (bs : List ℕ)
    (hl : 0 < leafBits) (hm : 0 < m) (hr : 1 ≤ r)
    (ω : (RandAC0.hashGenChildren w leafBits l m r bs hl hm hr).Ω) :
    wireCount ((RandAC0.hashGenChildren w leafBits l m r bs hl hm hr).circ ω) ≤
      200 * r ^ 3 * (l + m) * (l + genTreeBits w leafBits bs + 1) := by
  obtain ⟨f, g⟩ := ω
  let sub := genTreeBits w leafBits bs
  have hsub : 1 ≤ sub := genTreeBits_pos w leafBits hl bs
  have hsub_eq : sub - 1 + 1 = sub := Nat.sub_add_cancel hsub
  let rootW : AC0Circuit (w + 1 + l * sub) (w + 1) :=
    Circuit.wiring Unbounded.signature fun c => Fin.castAdd (l * sub) c
  let extractKids : AC0Circuit (w + 1 + l * sub) (l * (sub - 1 + 1)) :=
    Circuit.wiring Unbounded.signature fun idx =>
      Fin.natAdd (w + 1) (Fin.cast (by rw [hsub_eq]) idx)
  change wireCount (castCircuit (genTreeBits_cons_eq w leafBits l bs)
    (genTreeBits_hash_eq w leafBits m r bs) (rootW.append (castCircuit rfl (by rw [hsub_eq])
      ((hashCircuit l m (sub - 1) r f g).comp extractKids)))) ≤ _
  simp only [wireCount_castCircuit, wireCount_append, wireCount_comp,
    show wireCount rootW = 0 from wireCount_wiring _,
    show wireCount extractKids = 0 from wireCount_wiring _, zero_add]
  have h1 := wireCount_hashCircuit_simple_le (w := sub - 1) hm hr f g
  have h2 : l + (sub - 1) + 2 = l + sub + 1 := by omega
  exact h1.trans_eq (by rw [h2])

lemma RandAC0.hashGenChildren_allFalse (w leafBits l m r : ℕ) (bs : List ℕ)
    (hl : 0 < leafBits) (hm : 0 < m) (hr : 1 ≤ r)
    (u : Fin (genTreeBits w leafBits (l :: bs)) → Bool) (hu : ∀ k, u k = false)
    (ω : (RandAC0.hashGenChildren w leafBits l m r bs hl hm hr).Ω)
    (idx : Fin (genTreeBits w leafBits ((m * hashBuckets r) :: bs))) :
    ac0Eval ((RandAC0.hashGenChildren w leafBits l m r bs hl hm hr).circ ω) u idx = false := by
  obtain ⟨f, g⟩ := ω
  let sub := genTreeBits w leafBits bs
  have hsub : 1 ≤ sub := genTreeBits_pos w leafBits hl bs
  have hsub_eq : sub - 1 + 1 = sub := Nat.sub_add_cancel hsub
  let rootW : AC0Circuit (w + 1 + l * sub) (w + 1) :=
    Circuit.wiring Unbounded.signature fun c => Fin.castAdd (l * sub) c
  let extractKids : AC0Circuit (w + 1 + l * sub) (l * (sub - 1 + 1)) :=
    Circuit.wiring Unbounded.signature fun idx =>
      Fin.natAdd (w + 1) (Fin.cast (by rw [hsub_eq]) idx)
  let hashed : AC0Circuit (w + 1 + l * sub) ((m * hashBuckets r) * sub) :=
    castCircuit rfl (by rw [hsub_eq]) ((hashCircuit l m (sub - 1) r f g).comp extractKids)
  let u0 : Fin (w + 1 + l * sub) → Bool := u
  have hu0 : ∀ k, u0 k = false := hu
  change ac0Eval (castCircuit (genTreeBits_cons_eq w leafBits l bs)
    (genTreeBits_hash_eq w leafBits m r bs) (rootW.append hashed)) u0 idx = false
  rw [eval_castCircuit]
  refine Fin.addCases (m := w + 1) (n := (m * hashBuckets r) * sub) (fun c => ?_) (fun p => ?_)
    (Fin.cast (genTreeBits_hash_eq w leafBits m r bs).symm idx)
  · rw [ac0Eval_eq]; rw [Circuit.eval_append, Fin.append_left]
    dsimp only [rootW]; rw [Circuit.eval_wiring]; exact hu0 _
  · rw [ac0Eval_eq]; rw [Circuit.eval_append, Fin.append_right]
    change ac0Eval hashed _ p = false
    dsimp only [hashed]; rw [eval_castCircuit]
    simp only [extractKids, Circuit.eval_comp, Circuit.eval_wiring]
    exact eval_hashCircuit_allFalse l m (sub - 1) r f g _ (fun _ => hu0 _) _

lemma extendsTo_of_le {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ThresholdWeighting G} {n : ℕ} {X : HostGraph G Δ n}
    {H₁ H₂ : G.Subgraph} (hle : H₁ ≤ H₂) {ρ : PartialAssign Δ n}
    (h : ExtendsTo X H₂ ρ) : ExtendsTo X H₁ ρ := by
  rcases h with ⟨φ, hφ, hagree⟩
  let φ₁ : SubAssignment Δ n H₁ := fun v =>
    φ ⟨v.1, mem_subgraphVertsFinset.mpr (hle.1 (mem_subgraphVertsFinset.mp v.2))⟩
  refine ⟨φ₁, ?_, fun v hv x hρ => hagree v (hle.1 hv) x hρ⟩
  rw [mem_subCopies_iff_slot] at hφ ⊢
  intro e
  have he₂ : e.1 ∈ subgraphEdgesFinset H₂ :=
    mem_subgraphEdgesFinset.mpr (Subgraph.edgeSet_mono hle (mem_subgraphEdgesFinset.mp e.2))
  have hslot : slotOf Δ n H₁ φ₁ e = slotOf Δ n H₂ φ ⟨e.1, he₂⟩ := rfl
  rw [hslot]; exact hφ ⟨e.1, he₂⟩

lemma validPairedTree_genOK {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ThresholdWeighting G} {n : ℕ} {X : HostGraph G Δ n} {H H' : G.Subgraph}
    {w exactFrom : ℕ} {rem₁ rem₂ remTop : List V} {tail₁ tail₂ bsTop : List ℕ}
    {ρ : PartialAssign Δ n}
    {t : Fin (genTreeBits w (treeBits w tail₁ + treeBits w tail₂) bsTop) → Bool}
    (hv : ValidPairedTree X H H' w rem₁ rem₂ tail₁ tail₂ ρ exactFrom remTop bsTop t) :
    GenTreeOK w (treeBits w tail₁ + treeBits w tail₂)
      (Nat.add_pos_left (treeBits_pos w tail₁) _) bsTop t := by
  cases remTop <;> cases bsTop
  · exact validPairedLeaf_genOK hv.1
  · exact hv.elim
  · exact hv.elim
  · exact hv.1

lemma validPairedTree_root_false {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ThresholdWeighting G} {n : ℕ} {X : HostGraph G Δ n} {H H' : G.Subgraph}
    {w exactFrom : ℕ} {rem₁ rem₂ remTop : List V} {tail₁ tail₂ bsTop : List ℕ}
    {ρ : PartialAssign Δ n}
    {t : Fin (genTreeBits w (treeBits w tail₁ + treeBits w tail₂) bsTop) → Bool}
    (hv : ValidPairedTree X H H' w rem₁ rem₂ tail₁ tail₂ ρ exactFrom remTop bsTop t)
    (h0 : t ⟨0, genTreeBits_pos w _ (Nat.add_pos_left (treeBits_pos w tail₁) _) bsTop⟩ = false) :
    ¬ ExtendsTo X (H ⊔ H') ρ := by
  cases remTop <;> cases bsTop
  · have hL := hv.1
    dsimp only [ValidPairedLeaf] at hL
    rw [ite_eq_right_iff.mpr fun h => (Bool.noConfusion (h.symm.trans h0))] at hL
    exact hL.2
  · exact hv.elim
  · exact hv.elim
  · exact hv.2.1 h0

lemma validPairedTree_exact_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ThresholdWeighting G} {n : ℕ} {X : HostGraph G Δ n} {H H' : G.Subgraph}
    {w : ℕ} {rem₁ rem₂ remTop : List V} {tail₁ tail₂ bsTop : List ℕ}
    {ρ : PartialAssign Δ n}
    {t : Fin (genTreeBits w (treeBits w tail₁ + treeBits w tail₂) bsTop) → Bool}
    (hv : ValidPairedTree X H H' w rem₁ rem₂ tail₁ tail₂ ρ 0 remTop bsTop t) :
    t ⟨0, genTreeBits_pos w _ (Nat.add_pos_left (treeBits_pos w tail₁) _) bsTop⟩ = true ↔
      ExtendsTo X (H ⊔ H') ρ := by
  cases remTop <;> cases bsTop
  · exact hv.2 rfl
  · exact hv.elim
  · exact hv.elim
  · exact hv.2.2.1 rfl

lemma eval_maskPairInitCircuit_valid {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ThresholdWeighting G} {n : ℕ} {X : HostGraph G Δ n} {H H' : G.Subgraph}
    {w : ℕ} {ρ : PartialAssign Δ n} {rem₁ rem₂ : List V} {tail₁ tail₂ : List ℕ}
    {u₁ : Fin (treeBits w tail₁) → Bool} {u₂ : Fin (treeBits w tail₂) → Bool}
    (hv₁ : ValidSubtree X H w ρ rem₁ tail₁ u₁) (hv₂ : ValidSubtree X H' w ρ rem₂ tail₂ u₂) :
    ValidPairedLeaf X H H' w ρ rem₁ rem₂ tail₁ tail₂
      (ac0Eval (maskPairInitCircuit (treeBits w tail₁) (treeBits w tail₂)
        (treeBits_pos w tail₁) (treeBits_pos w tail₂)) (Fin.append u₁ u₂)) := by
  let l₁ := treeBits w tail₁
  let l₂ := treeBits w tail₂
  have hbit : ∀ idx : Fin (l₁ + l₂),
      ac0Eval (maskPairInitCircuit l₁ l₂ (treeBits_pos w tail₁) (treeBits_pos w tail₂))
        (Fin.append u₁ u₂) idx =
      ((u₁ ⟨0, treeBits_pos w tail₁⟩ && u₂ ⟨0, treeBits_pos w tail₂⟩) &&
        Fin.append u₁ u₂ idx) := by
    intro idx
    dsimp only [maskPairInitCircuit]
    rw [ac0Eval_eq, Circuit.eval_comp]
    have hand : Circuit.eval (and2Circuit (Fin.castAdd l₂ ⟨0, treeBits_pos w tail₁⟩)
        (Fin.natAdd l₁ ⟨0, treeBits_pos w tail₂⟩)) Unbounded.interpretation
        (Fin.append u₁ u₂) =
        fun _ : Fin 1 => (u₁ ⟨0, treeBits_pos w tail₁⟩ && u₂ ⟨0, treeBits_pos w tail₂⟩) := by
      funext a; fin_cases a
      change ac0Eval (and2Circuit _ _) (Fin.append u₁ u₂) 0 = _
      rw [eval_and2Circuit, Fin.append_left, Fin.append_right]
    have hinp : ((and2Circuit (Fin.castAdd l₂ ⟨0, treeBits_pos w tail₁⟩)
          (Fin.natAdd l₁ ⟨0, treeBits_pos w tail₂⟩)).append
        (Circuit.wiring Unbounded.signature id)).eval Unbounded.interpretation
        (Fin.append u₁ u₂) =
        Fin.append (fun _ : Fin 1 =>
          u₁ ⟨0, treeBits_pos w tail₁⟩ && u₂ ⟨0, treeBits_pos w tail₂⟩) (Fin.append u₁ u₂) := by
      funext q
      refine Fin.addCases (fun a => ?_) (fun b => ?_) q
      · rw [Circuit.eval_append, Fin.append_left, hand, Fin.append_left]
      · rw [Circuit.eval_append, Fin.append_right, Circuit.eval_wiring, Fin.append_right]; rfl
    change ac0Eval (maskBitsCircuit (l₁ + l₂)) _ idx = _
    rw [hinp, eval_maskBitsCircuit]
  dsimp only [ValidPairedLeaf]
  have h0 : ac0Eval (maskPairInitCircuit l₁ l₂ (treeBits_pos w tail₁) (treeBits_pos w tail₂))
      (Fin.append u₁ u₂) ⟨0, Nat.add_pos_left (treeBits_pos w tail₁) l₂⟩ =
      (u₁ ⟨0, treeBits_pos w tail₁⟩ && u₂ ⟨0, treeBits_pos w tail₂⟩) := by
    have h := hbit ⟨0, Nat.add_pos_left (treeBits_pos w tail₁) l₂⟩
    have hfa : Fin.append u₁ u₂ ⟨0, Nat.add_pos_left (treeBits_pos w tail₁) l₂⟩ =
        u₁ ⟨0, treeBits_pos w tail₁⟩ := by
      change Fin.append u₁ u₂ (Fin.castAdd l₂ ⟨0, treeBits_pos w tail₁⟩) = _
      exact Fin.append_left u₁ u₂ _
    rw [h, hfa]
    cases u₁ ⟨0, treeBits_pos w tail₁⟩ <;> cases u₂ ⟨0, treeBits_pos w tail₂⟩ <;> rfl
  rw [h0]
  by_cases hboth : (u₁ ⟨0, treeBits_pos w tail₁⟩ && u₂ ⟨0, treeBits_pos w tail₂⟩) = true
  · simp only [hboth, ↓reduceIte]
    have h1t : u₁ ⟨0, treeBits_pos w tail₁⟩ = true := (Bool.and_eq_true _ _).mp hboth |>.1
    have h2t : u₂ ⟨0, treeBits_pos w tail₂⟩ = true := (Bool.and_eq_true _ _).mp hboth |>.2
    have hfst : pairFst (ac0Eval (maskPairInitCircuit l₁ l₂ (treeBits_pos w tail₁)
        (treeBits_pos w tail₂)) (Fin.append u₁ u₂)) = u₁ := by
      funext i; change ac0Eval _ _ (Fin.castAdd l₂ i) = u₁ i
      rw [hbit, hboth, Bool.true_and, Fin.append_left]
    have hsnd : pairSnd (ac0Eval (maskPairInitCircuit l₁ l₂ (treeBits_pos w tail₁)
        (treeBits_pos w tail₂)) (Fin.append u₁ u₂)) = u₂ := by
      funext j; change ac0Eval _ _ (Fin.natAdd l₁ j) = u₂ j
      rw [hbit, hboth, Bool.true_and, Fin.append_right]
    rw [hfst, hsnd]
    exact ⟨hv₁, hv₂, h2t⟩
  · simp only [hboth]
    have hbf : (u₁ ⟨0, treeBits_pos w tail₁⟩ && u₂ ⟨0, treeBits_pos w tail₂⟩) = false :=
      Bool.eq_false_iff.mpr hboth
    refine ⟨fun idx => by rw [hbit idx, hbf]; rfl, fun hext => ?_⟩
    have h1t : u₁ ⟨0, treeBits_pos w tail₁⟩ = true :=
      (validSubtree_root_iff hv₁).mpr (extendsTo_of_le le_sup_left hext)
    have h2t : u₂ ⟨0, treeBits_pos w tail₂⟩ = true :=
      (validSubtree_root_iff hv₂).mpr (extendsTo_of_le le_sup_right hext)
    rw [h1t, h2t] at hbf; exact Bool.noConfusion hbf

lemma eval_matchPairDetCircuit_allFalse (w b₁ b₂ : ℕ) (tail₁ tail₂ : List ℕ)
    (u : Fin (treeBits w (b₁ :: tail₁) + treeBits w (b₂ :: tail₂)) → Bool)
    (hu : ∀ k, u k = false)
    (idx : Fin (genTreeBits w (treeBits w tail₁ + treeBits w tail₂) [b₁])) :
    ac0Eval (matchPairDetCircuit w b₁ b₂ tail₁ tail₂) u idx = false := by
  let s₁ := treeBits w tail₁
  let s₂ := treeBits w tail₂
  let inBits := treeBits w (b₁ :: tail₁) + treeBits w (b₂ :: tail₂)
  refine Fin.addCases (m := w + 1) (n := b₁ * (s₁ + s₂)) (fun c => ?_) (fun p => ?_) idx
  · change ((matchPairRootW w b₁ b₂ tail₁ tail₂).append
      (stackCircuits (matchPairC w b₁ b₂ tail₁ tail₂))).eval Unbounded.interpretation u
      (Fin.castAdd (b₁ * (s₁ + s₂)) c) = false
    rw [Circuit.eval_append, Fin.append_left]
    dsimp only [matchPairRootW]; rw [Circuit.eval_wiring]; exact hu _
  · obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective p
    change ((matchPairRootW w b₁ b₂ tail₁ tail₂).append
      (stackCircuits (matchPairC w b₁ b₂ tail₁ tail₂))).eval Unbounded.interpretation u
      (Fin.natAdd (w + 1) (finProdFinEquiv (i, k))) = false
    rw [Circuit.eval_append, Fin.append_right]
    change ac0Eval (stackCircuits (matchPairC w b₁ b₂ tail₁ tail₂)) u
      (finProdFinEquiv (i, k)) = false
    rw [eval_stackCircuits]
    dsimp only [matchPairC]
    refine Fin.addCases (m := s₁) (n := s₂) (fun k₁ => ?_) (fun k₂ => ?_) k
    · rw [ac0Eval_eq]
      rw [Circuit.eval_comp, Circuit.eval_append, Fin.append_left, Circuit.eval_comp,
        Circuit.eval_append]
      let st := ((Circuit.pi fun j : Fin b₂ =>
          (eqNonNullWordCircuit w).comp ((matchPairChild1Root w b₁ b₂ tail₁ tail₂ i).append
            (matchPairChild2Root w b₁ b₂ tail₁ tail₂ j))).append
        (Circuit.wiring Unbounded.signature id)).eval Unbounded.interpretation u
      let b0 := ((orCircuit fun j : Fin b₂ => Fin.castAdd inBits j).eval
        Unbounded.interpretation st) 0
      have hb0 : (orCircuit fun j : Fin b₂ => Fin.castAdd inBits j).eval
          Unbounded.interpretation st = fun _ : Fin 1 => b0 := by
        funext a; fin_cases a; rfl
      rw [hb0]
      change ac0Eval (maskBitsCircuit s₁) (Fin.append (fun _ : Fin 1 => b0) _) k₁ = false
      rw [eval_maskBitsCircuit]
      have harg2 : ((matchPairChild1W w b₁ b₂ tail₁ tail₂ i).comp
          (Circuit.wiring Unbounded.signature fun k' => Fin.natAdd b₂ k')).eval
          Unbounded.interpretation st k₁ = false := by
        simp only [st, matchPairChild1W, Circuit.eval_comp, Circuit.eval_wiring,
          Circuit.eval_append, Function.comp_apply, Fin.append_right, id_eq]
        exact hu _
      rw [harg2, Bool.and_false]
    · rw [ac0Eval_eq]
      rw [Circuit.eval_comp, Circuit.eval_append, Fin.append_right, Circuit.eval_comp,
        Circuit.eval_append]
      let st := ((Circuit.pi fun j : Fin b₂ =>
          (eqNonNullWordCircuit w).comp ((matchPairChild1Root w b₁ b₂ tail₁ tail₂ i).append
            (matchPairChild2Root w b₁ b₂ tail₁ tail₂ j))).append
        (Circuit.wiring Unbounded.signature id)).eval Unbounded.interpretation u
      have hpack : (stackCircuits fun j : Fin b₂ =>
          (matchPairChild2W w b₁ b₂ tail₁ tail₂ j).comp
            (Circuit.wiring Unbounded.signature fun k' => Fin.natAdd b₂ k')).eval
          Unbounded.interpretation st =
          fun idx => (fun (_ : Fin b₂) (_ : Fin s₂) => false)
            (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 := by
        funext idx
        obtain ⟨⟨j, c⟩, rfl⟩ := finProdFinEquiv.surjective idx
        change ac0Eval (stackCircuits _) st (finProdFinEquiv (j, c)) = false
        rw [eval_stackCircuits]
        simp only [st, matchPairChild2W, Circuit.eval_comp, Circuit.eval_wiring,
          Circuit.eval_append, Function.comp_apply, Fin.append_right, id_eq]
        exact hu _
      rw [hpack]
      exact (eval_selectOrBitsCircuit b₂ s₂ _ (fun _ _ => false) k₂).trans (by simp)

lemma eval_matchPairDetCircuit_valid {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ThresholdWeighting G} {n : ℕ} (hn : 1 ≤ n) {X : HostGraph G Δ n} {H H' : G.Subgraph}
    {ρ : PartialAssign Δ n} {v : V} (hnone : ρ v = none)
    {rem₁ rem₂ : List V} {b₁ b₂ : ℕ} {tail₁ tail₂ : List ℕ}
    {u : Fin (treeBits (vertWordBits n) (b₁ :: tail₁) +
      treeBits (vertWordBits n) (b₂ :: tail₂)) → Bool}
    (hv : ValidPairedLeaf X H H' (vertWordBits n) ρ (v :: rem₁) (v :: rem₂)
      (b₁ :: tail₁) (b₂ :: tail₂) u) :
    let out := ac0Eval (matchPairDetCircuit (vertWordBits n) b₁ b₂ tail₁ tail₂) u
    genRootWord out = treeRootWord (pairFst u) ∧
    ValidPairedTree X H H' (vertWordBits n) rem₁ rem₂ tail₁ tail₂ ρ 2 [v] [b₁] out := by
  let w := vertWordBits n
  let s₁ := treeBits w tail₁
  let s₂ := treeBits w tail₂
  let inBits := treeBits w (b₁ :: tail₁) + treeBits w (b₂ :: tail₂)
  let out := ac0Eval (matchPairDetCircuit w b₁ b₂ tail₁ tail₂) u
  have hroot : genRootWord out = treeRootWord (pairFst u) := by
    funext c
    change ((matchPairRootW w b₁ b₂ tail₁ tail₂).append
      (stackCircuits (matchPairC w b₁ b₂ tail₁ tail₂))).eval Unbounded.interpretation u
      (Fin.castAdd (b₁ * (s₁ + s₂)) c) = pairFst u (Fin.castAdd (b₁ * s₁) c)
    rw [Circuit.eval_append, Fin.append_left]
    dsimp only [matchPairRootW]; rw [Circuit.eval_wiring]; rfl
  refine ⟨hroot, ?_⟩
  by_cases hu0 : u ⟨0, Nat.add_pos_left (treeBits_pos w (b₁ :: tail₁)) _⟩ = true
  · dsimp only [ValidPairedLeaf] at hv
    simp only [hu0, ↓reduceIte] at hv
    rcases hv with ⟨hv₁, hv₂, hu2_0⟩
    rcases hv₁ with ⟨hok₁, hroot₁, hch₁, huniq₁, hcomp₁⟩
    rcases hv₂ with ⟨hok₂, hroot₂, hch₂, huniq₂, hcomp₂⟩
    let flag (i : Fin b₁) (j : Fin b₂) : Bool :=
      decide (treeRootWord (treeChild (pairFst u) i) = treeRootWord (treeChild (pairSnd u) j) ∧
        treeRootWord (treeChild (pairFst u) i) 0 = true)
    have hflag_eval : ∀ (i : Fin b₁) (j : Fin b₂),
        ac0Eval ((eqNonNullWordCircuit w).comp ((matchPairChild1Root w b₁ b₂ tail₁ tail₂ i).append
          (matchPairChild2Root w b₁ b₂ tail₁ tail₂ j))) u 0 =
          flag i j := by
      intro i j
      have harg : ((matchPairChild1Root w b₁ b₂ tail₁ tail₂ i).append
          (matchPairChild2Root w b₁ b₂ tail₁ tail₂ j)).eval Unbounded.interpretation u =
          Fin.append (treeRootWord (treeChild (pairFst u) i))
            (treeRootWord (treeChild (pairSnd u) j)) := by
        funext c
        refine Fin.addCases (fun c1 => ?_) (fun c2 => ?_) c
        · rw [Fin.append_left, treeChild_root_eq_wire, Circuit.eval_append, Fin.append_left]
          dsimp only [matchPairChild1Root]; rw [Circuit.eval_wiring]; rfl
        · rw [Fin.append_right, treeChild_root_eq_wire, Circuit.eval_append, Fin.append_right]
          dsimp only [matchPairChild2Root]; rw [Circuit.eval_wiring]; rfl
      rw [ac0Eval_eq, Circuit.eval_comp, harg]
      exact (eval_eqNonNullWordCircuit w _ _).trans
        (by dsimp only [flag]; congr 1; exact propext and_comm)
    have hch_fst : ∀ (i : Fin b₁) (k : Fin s₁),
        pairFst (genChild out i) k =
          (decide (∃ j : Fin b₂, flag i j = true) && treeChild (pairFst u) i k) := by
      intro i k
      change ((matchPairRootW w b₁ b₂ tail₁ tail₂).append
        (stackCircuits (matchPairC w b₁ b₂ tail₁ tail₂))).eval Unbounded.interpretation u
        (Fin.natAdd (w + 1) (finProdFinEquiv (i, Fin.castAdd s₂ k))) = _
      rw [Circuit.eval_append, Fin.append_right]
      change ac0Eval (stackCircuits (matchPairC w b₁ b₂ tail₁ tail₂)) u
        (finProdFinEquiv (i, Fin.castAdd s₂ k)) = _
      rw [eval_stackCircuits]
      dsimp only [matchPairC]
      rw [ac0Eval_eq]
      rw [Circuit.eval_comp, Circuit.eval_append, Fin.append_left, Circuit.eval_comp,
        Circuit.eval_append]
      let st := ((Circuit.pi fun j : Fin b₂ =>
          (eqNonNullWordCircuit w).comp ((matchPairChild1Root w b₁ b₂ tail₁ tail₂ i).append
            (matchPairChild2Root w b₁ b₂ tail₁ tail₂ j))).append
        (Circuit.wiring Unbounded.signature id)).eval Unbounded.interpretation u
      have hb0 : (orCircuit fun j : Fin b₂ => Fin.castAdd inBits j).eval
          Unbounded.interpretation st =
          fun _ : Fin 1 => decide (∃ j : Fin b₂, flag i j = true) := by
        funext a; fin_cases a
        change ac0Eval (orCircuit fun j : Fin b₂ => Fin.castAdd inBits j) st 0 = _
        rw [eval_orCircuit]
        refine decide_eq_decide.mpr (exists_congr fun j => ?_)
        simp only [st, inBits, Circuit.eval_append, Fin.append_left, Circuit.eval_pi]
        exact congrArg (· = true) (hflag_eval i j) |> Eq.to_iff
      have harg2 : ((matchPairChild1W w b₁ b₂ tail₁ tail₂ i).comp
          (Circuit.wiring Unbounded.signature fun k' => Fin.natAdd b₂ k')).eval
          Unbounded.interpretation st = treeChild (pairFst u) i := by
        funext c
        simp only [st, matchPairChild1W, Circuit.eval_comp, Circuit.eval_wiring,
          Circuit.eval_append, Function.comp_apply, Fin.append_right, id_eq]; rfl
      rw [hb0, harg2]
      exact eval_maskBitsCircuit s₁ (decide (∃ j : Fin b₂, flag i j = true))
        (treeChild (pairFst u) i) k
    have hch_snd : ∀ (i : Fin b₁) (k : Fin s₂),
        pairSnd (genChild out i) k =
          decide (∃ j : Fin b₂, flag i j = true ∧ treeChild (pairSnd u) j k = true) := by
      intro i k
      change ((matchPairRootW w b₁ b₂ tail₁ tail₂).append
        (stackCircuits (matchPairC w b₁ b₂ tail₁ tail₂))).eval Unbounded.interpretation u
        (Fin.natAdd (w + 1) (finProdFinEquiv (i, Fin.natAdd s₁ k))) = _
      rw [Circuit.eval_append, Fin.append_right]
      change ac0Eval (stackCircuits (matchPairC w b₁ b₂ tail₁ tail₂)) u
        (finProdFinEquiv (i, Fin.natAdd s₁ k)) = _
      rw [eval_stackCircuits]
      dsimp only [matchPairC]
      rw [ac0Eval_eq]
      rw [Circuit.eval_comp, Circuit.eval_append, Fin.append_right, Circuit.eval_comp,
        Circuit.eval_append]
      let st := ((Circuit.pi fun j : Fin b₂ =>
          (eqNonNullWordCircuit w).comp ((matchPairChild1Root w b₁ b₂ tail₁ tail₂ i).append
            (matchPairChild2Root w b₁ b₂ tail₁ tail₂ j))).append
        (Circuit.wiring Unbounded.signature id)).eval Unbounded.interpretation u
      have hsel : (Circuit.wiring Unbounded.signature fun j' : Fin b₂ =>
          Fin.castAdd inBits j').eval Unbounded.interpretation st = flag i := by
        funext j
        simp only [st, inBits, Circuit.eval_wiring, Circuit.eval_append, Function.comp_apply,
          Fin.append_left, Circuit.eval_pi]
        exact hflag_eval i j
      have hpack : (stackCircuits fun j' : Fin b₂ =>
          (matchPairChild2W w b₁ b₂ tail₁ tail₂ j').comp
            (Circuit.wiring Unbounded.signature fun k' => Fin.natAdd b₂ k')).eval
          Unbounded.interpretation st =
          fun idx => treeChild (pairSnd u) (finProdFinEquiv.symm idx).1
            (finProdFinEquiv.symm idx).2 := by
        funext idx
        obtain ⟨⟨j, c⟩, rfl⟩ := finProdFinEquiv.surjective idx
        change ac0Eval (stackCircuits _) st (finProdFinEquiv (j, c)) = _
        rw [eval_stackCircuits, Equiv.symm_apply_apply]
        simp only [st, matchPairChild2W, Circuit.eval_comp, Circuit.eval_wiring,
          Circuit.eval_append, Function.comp_apply, Fin.append_right, id_eq]; rfl
      rw [hsel, hpack]
      exact eval_selectOrBitsCircuit b₂ s₂ (flag i) (fun j => treeChild (pairSnd u) j) k
    have hflag_uniq : ∀ (i : Fin b₁) (j₁ j₂ : Fin b₂),
        flag i j₁ = true → flag i j₂ = true → j₁ = j₂ := by
      intro i j₁ j₂ h1 h2
      obtain ⟨heq1, h01⟩ := decide_eq_true_eq.mp h1
      obtain ⟨heq2, _⟩ := decide_eq_true_eq.mp h2
      have hb1 : treeChild (pairSnd u) j₁ ⟨0, treeBits_pos w tail₂⟩ = true := by
        rw [← treeRootWord_bit0 (treeChild (pairSnd u) j₁), ← heq1]; exact h01
      have hb2 : treeChild (pairSnd u) j₂ ⟨0, treeBits_pos w tail₂⟩ = true := by
        rw [← treeRootWord_bit0 (treeChild (pairSnd u) j₂), ← heq2]; exact h01
      exact huniq₂ j₁ j₂ hb1 hb2 (heq1.symm.trans heq2)
    have hch_live : ∀ i : Fin b₁,
        genChild out i ⟨0, Nat.add_pos_left (treeBits_pos w tail₁) _⟩ = true ↔
          ∃ j : Fin b₂, flag i j = true := by
      intro i
      have h0 := hch_fst i ⟨0, treeBits_pos w tail₁⟩
      change genChild out i ⟨0, Nat.add_pos_left (treeBits_pos w tail₁) _⟩ = _ at h0
      rw [h0, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · exact fun h => h.1
      · rintro ⟨j, hj⟩
        obtain ⟨_, h01⟩ := decide_eq_true_eq.mp hj
        exact ⟨⟨j, hj⟩, by rwa [← treeRootWord_bit0 (treeChild (pairFst u) i)]⟩
    have hch_allFalse : ∀ i : Fin b₁,
        genChild out i ⟨0, Nat.add_pos_left (treeBits_pos w tail₁) _⟩ = false →
        ∀ idx, genChild out i idx = false := by
      intro i hf idx
      have hno : ∀ j : Fin b₂, flag i j = false := fun j => by
        by_contra hne
        have hjt : flag i j = true := Bool.eq_true_of_not_eq_false hne
        have ht := (hch_live i).mpr ⟨j, hjt⟩
        rw [hf] at ht; exact Bool.noConfusion ht
      refine Fin.addCases (m := s₁) (n := s₂) (fun k₁ => ?_) (fun k₂ => ?_) idx
      · change pairFst (genChild out i) k₁ = false
        rw [hch_fst i k₁]
        have : decide (∃ j : Fin b₂, flag i j = true) = false := by
          rw [decide_eq_false_iff_not]; rintro ⟨j, hj⟩; rw [hno j] at hj; exact Bool.noConfusion hj
        rw [this]; rfl
      · change pairSnd (genChild out i) k₂ = false
        rw [hch_snd i k₂, decide_eq_false_iff_not]
        rintro ⟨j, hj, _⟩; rw [hno j] at hj; exact Bool.noConfusion hj
    have hch_match : ∀ (i : Fin b₁) (j : Fin b₂), flag i j = true →
        pairFst (genChild out i) = treeChild (pairFst u) i ∧
        pairSnd (genChild out i) = treeChild (pairSnd u) j := by
      intro i j hj
      constructor
      · funext k; rw [hch_fst i k, decide_eq_true ⟨j, hj⟩, Bool.true_and]
      · funext k; rw [hch_snd i k]
        cases hc : treeChild (pairSnd u) j k
        · rw [decide_eq_false_iff_not]; rintro ⟨j', hj', hk'⟩
          have := hflag_uniq i j' j hj' hj; subst this; rw [hc] at hk'; exact Bool.noConfusion hk'
        · exact decide_eq_true ⟨j, hj, hc⟩
    have hok_out : GenTreeOK w (treeBits w tail₁ + treeBits w tail₂)
        (Nat.add_pos_left (treeBits_pos w tail₁) _) [b₁] out := by
      refine ⟨hroot ▸ hok₁.1, fun i h0 => hch_allFalse i h0, fun h0 => ?_⟩
      rw [hroot] at h0
      have hu0' : treeRootWord (pairFst u) 0 = true := by
        rw [treeRootWord_bit0 (pairFst u)]; exact hu0
      rw [h0] at hu0'; exact Bool.noConfusion hu0'
    refine ⟨hok_out, fun h0 => ?_, fun h => by omega, ?_, ?_, ?_⟩
    · rw [hroot] at h0
      have hu0' : treeRootWord (pairFst u) 0 = true := by
        rw [treeRootWord_bit0 (pairFst u)]; exact hu0
      rw [h0] at hu0'; exact Bool.noConfusion hu0'
    · intro i hi
      obtain ⟨j, hj⟩ := (hch_live i).mp hi
      obtain ⟨heq_word, h01⟩ := decide_eq_true_eq.mp hj
      obtain ⟨hfst_eq, hsnd_eq⟩ := hch_match i j hj
      have hi1 : treeChild (pairFst u) i ⟨0, treeBits_pos w tail₁⟩ = true := by
        rwa [← treeRootWord_bit0 (treeChild (pairFst u) i)]
      have hj2 : treeChild (pairSnd u) j ⟨0, treeBits_pos w tail₂⟩ = true := by
        rw [← treeRootWord_bit0 (treeChild (pairSnd u) j), ← heq_word]; exact h01
      obtain ⟨x₁, hrx₁, hvx₁⟩ := hch₁ i hi1
      obtain ⟨x₂, hrx₂, hvx₂⟩ := hch₂ j hj2
      have hx_eq : x₁ = x₂ := Fin.ext (encodeNatWord_inj
        (partSize_lt_two_pow_vertWordBits Δ hn v x₁)
        (partSize_lt_two_pow_vertWordBits Δ hn v x₂) (hrx₁.symm.trans (heq_word.trans hrx₂)))
      subst hx_eq
      refine ⟨x₁, by change treeRootWord (pairFst (genChild out i)) = _; rw [hfst_eq]; exact hrx₁,
        (validSubtree_root_iff hvx₁).mp hi1, (validSubtree_root_iff hvx₂).mp hj2, ?_, fun h => by
          omega⟩
      dsimp only [ValidPairedLeaf]
      split_ifs with hcond
      · rw [hfst_eq, hsnd_eq]; exact ⟨hvx₁, hvx₂, hj2⟩
      · exact (hcond hi).elim
    · intro i₁ i₂ hi₁ hi₂ hEq
      obtain ⟨j₁, hj₁⟩ := (hch_live i₁).mp hi₁
      obtain ⟨j₂, hj₂⟩ := (hch_live i₂).mp hi₂
      obtain ⟨hfst₁, _⟩ := hch_match i₁ j₁ hj₁
      obtain ⟨hfst₂, _⟩ := hch_match i₂ j₂ hj₂
      have h1 : treeChild (pairFst u) i₁ ⟨0, treeBits_pos w tail₁⟩ = true := by
        rw [← treeRootWord_bit0 (treeChild (pairFst u) i₁)]
        exact (decide_eq_true_eq.mp hj₁).2
      have h2 : treeChild (pairFst u) i₂ ⟨0, treeBits_pos w tail₁⟩ = true := by
        rw [← treeRootWord_bit0 (treeChild (pairFst u) i₂)]
        exact (decide_eq_true_eq.mp hj₂).2
      change treeRootWord (pairFst (genChild out i₁)) =
        treeRootWord (pairFst (genChild out i₂)) at hEq
      rw [hfst₁, hfst₂] at hEq
      exact huniq₁ i₁ i₂ h1 h2 hEq
    · intro x hx
      obtain ⟨i, hi1, hri⟩ := hcomp₁ x (extendsTo_of_le le_sup_left hx)
      obtain ⟨j, hj2, hrj⟩ := hcomp₂ x (extendsTo_of_le le_sup_right hx)
      have hj : flag i j = true := decide_eq_true ⟨hri.trans hrj.symm, by
        rw [treeRootWord_bit0 (treeChild (pairFst u) i)]; exact hi1⟩
      obtain ⟨hfst_eq, _⟩ := hch_match i j hj
      exact ⟨i, (hch_live i).mpr ⟨j, hj⟩, by
        change treeRootWord (pairFst (genChild out i)) = _; rw [hfst_eq]; exact hri⟩
  · dsimp only [ValidPairedLeaf] at hv
    rw [ite_eq_right_iff.mpr fun h => (Bool.noConfusion (h.symm.trans (Bool.eq_false_iff.mpr hu0)))]
      at hv
    rcases hv with ⟨hall_false, hno_ext⟩
    have hout_false : ∀ idx, out idx = false :=
      eval_matchPairDetCircuit_allFalse w b₁ b₂ tail₁ tail₂ u hall_false
    refine ⟨allFalse_genTreeOK w _ _ [b₁] out hout_false, fun _ => hno_ext, fun h => by omega,
      fun i hi => by rw [show genChild out i _ = false from hout_false _] at hi
                     exact Bool.noConfusion hi,
      fun i₁ _ hi₁ => by rw [show genChild out i₁ _ = false from hout_false _] at hi₁
                         exact Bool.noConfusion hi₁,
      fun x hx => (hno_ext (extendsTo_of_update hnone hx)).elim⟩

lemma RandAC0.hashGenChildren_failProb_le {w leafBits l m r : ℕ} {bs : List ℕ}
    (hl : 0 < leafBits) (hm : 0 < m) (hr : 1 ≤ r)
    (t : Fin (genTreeBits w leafBits (l :: bs)) → Bool)
    (hok : GenTreeOK w leafBits hl (l :: bs) t)
    (hcard : (Finset.univ.filter fun i : Fin l =>
        genChild t i ⟨0, genTreeBits_pos w leafBits hl bs⟩ = true).card ≤ m) :
    (RandAC0.hashGenChildren w leafBits l m r bs hl hm hr).failProb t (fun t' =>
      GenTreeOK w leafBits hl ((m * hashBuckets r) :: bs) t' ∧
      genRootWord t' = genRootWord t ∧
      ∃ loc : Fin l → Fin (m * hashBuckets r),
        (∀ i₁ i₂, genChild t i₁ ⟨0, genTreeBits_pos w leafBits hl bs⟩ = true →
          genChild t i₂ ⟨0, genTreeBits_pos w leafBits hl bs⟩ = true →
          loc i₁ = loc i₂ → i₁ = i₂) ∧
        (∀ i, genChild t i ⟨0, genTreeBits_pos w leafBits hl bs⟩ = true →
          genChild t' (loc i) = genChild t i) ∧
        (∀ j, genChild t' j ⟨0, genTreeBits_pos w leafBits hl bs⟩ = true →
          ∃ i, genChild t i ⟨0, genTreeBits_pos w leafBits hl bs⟩ = true ∧ loc i = j)) ≤
      3 * (m : ℝ) * (1 / 2 : ℝ) ^ r := by
  let sub := genTreeBits w leafBits bs
  have hsub : 1 ≤ sub := genTreeBits_pos w leafBits hl bs
  have hsub_eq : sub - 1 + 1 = sub := Nat.sub_add_cancel hsub
  let xs : Fin l → Word (sub - 1) := fun i k => genChild t i (Fin.cast hsub_eq k)
  have hxs_ok : ∀ i, WordOK (xs i) := fun i h0 k =>
    genTreeOK_bit0_false (hok.2.1 i) h0 (Fin.cast hsub_eq k)
  have hxs_card : (Finset.univ.filter fun i : Fin l => xs i 0 = true).card ≤ m := hcard
  have hlem := RandAC0.hash_failProb_le hm hr xs hxs_ok hxs_card
  refine le_trans ?_ hlem
  refine Finset.sum_le_sum fun hg _ => ?_
  have hhc : (RandAC0.hash l m (sub - 1) r hm hr).circ hg =
      hashCircuit l m (sub - 1) r hg.1 hg.2 := rfl
  by_cases hpres : PreservesNonNullWords xs
      (unpackWords (ac0Eval (hashCircuit l m (sub - 1) r hg.1 hg.2) (packWords xs)))
  · suffices hgood :
        let t' := ac0Eval ((RandAC0.hashGenChildren w leafBits l m r bs hl hm hr).circ hg) t
        GenTreeOK w leafBits hl ((m * hashBuckets r) :: bs) t' ∧
        genRootWord t' = genRootWord t ∧
        ∃ loc : Fin l → Fin (m * hashBuckets r),
          (∀ i₁ i₂, genChild t i₁ ⟨0, genTreeBits_pos w leafBits hl bs⟩ = true →
            genChild t i₂ ⟨0, genTreeBits_pos w leafBits hl bs⟩ = true →
            loc i₁ = loc i₂ → i₁ = i₂) ∧
          (∀ i, genChild t i ⟨0, genTreeBits_pos w leafBits hl bs⟩ = true →
            genChild t' (loc i) = genChild t i) ∧
          (∀ j, genChild t' j ⟨0, genTreeBits_pos w leafBits hl bs⟩ = true →
            ∃ i, genChild t i ⟨0, genTreeBits_pos w leafBits hl bs⟩ = true ∧ loc i = j) by
      dsimp only at hgood ⊢
      simp only [hgood, and_self, hhc, hpres, ↓reduceIte, le_rfl]
    let t' := ac0Eval ((RandAC0.hashGenChildren w leafBits l m r bs hl hm hr).circ hg) t
    let hg' : (Fin l → Fin m) × (Fin r → Fin l → Fin (hashBuckets r)) := hg
    let t0 : Fin (w + 1 + l * sub) → Bool := t
    let rootW : AC0Circuit (w + 1 + l * sub) (w + 1) :=
      Circuit.wiring Unbounded.signature fun c => Fin.castAdd (l * sub) c
    let extr : AC0Circuit (w + 1 + l * sub) (l * (sub - 1 + 1)) :=
      Circuit.wiring Unbounded.signature fun idx =>
        Fin.natAdd (w + 1) (Fin.cast (by rw [hsub_eq]) idx)
    have hroot : genRootWord t' = genRootWord t := by
      funext c
      change ac0Eval (castCircuit (genTreeBits_cons_eq w leafBits l bs)
        (genTreeBits_hash_eq w leafBits m r bs) (rootW.append (castCircuit rfl (by rw [hsub_eq])
        ((hashCircuit l m (sub - 1) r hg'.1 hg'.2).comp extr)))) t
          (Fin.cast (genTreeBits_hash_eq w leafBits m r bs)
            (Fin.castAdd ((m * hashBuckets r) * sub) c)) = t0 (Fin.castAdd (l * sub) c)
      rw [eval_castCircuit]
      change (rootW.append _).eval Unbounded.interpretation _
        (Fin.castAdd ((m * hashBuckets r) * sub) c) = _
      rw [Circuit.eval_append, Fin.append_left]
      simp [rootW, Circuit.eval_wiring, t0]
    have hpack_eq :
        (fun idx : Fin (l * (sub - 1 + 1)) =>
            t0 (Fin.natAdd (w + 1) (Fin.cast (by rw [hsub_eq]) idx))) =
          packWords xs := by
      funext idx
      obtain ⟨⟨i, c⟩, rfl⟩ := finProdFinEquiv.surjective idx
      simp only [packWords_apply, Equiv.symm_apply_apply, xs, genChild_apply, t0]
      congr 1; apply Fin.ext; simp [finProdFinEquiv, hsub_eq, sub]
    have hchild_eq : ∀ (o : Fin (m * hashBuckets r)) (c : Fin (sub - 1 + 1)),
        genChild t' o (Fin.cast hsub_eq c) =
          unpackWords (ac0Eval (hashCircuit l m (sub - 1) r hg'.1 hg'.2) (packWords xs)) o c := by
      intro o c
      change ac0Eval (castCircuit (genTreeBits_cons_eq w leafBits l bs)
        (genTreeBits_hash_eq w leafBits m r bs) (rootW.append (castCircuit rfl (by rw [hsub_eq])
        ((hashCircuit l m (sub - 1) r hg'.1 hg'.2).comp extr)))) t
          (Fin.cast (genTreeBits_hash_eq w leafBits m r bs)
            (Fin.natAdd (w + 1) (finProdFinEquiv (o, Fin.cast hsub_eq c)))) = _
      rw [eval_castCircuit]
      change (rootW.append (castCircuit rfl (by rw [hsub_eq])
        ((hashCircuit l m (sub - 1) r hg'.1 hg'.2).comp extr))).eval Unbounded.interpretation _
          (Fin.natAdd (w + 1) (finProdFinEquiv (o, Fin.cast hsub_eq c))) = _
      rw [Circuit.eval_append, Fin.append_right]
      change ac0Eval (castCircuit rfl (by rw [hsub_eq]) _) _ _ = _
      rw [eval_castCircuit]
      simp only [extr, ac0Eval_eq, Circuit.eval_comp, Circuit.eval_wiring, unpackWords_apply]
      have harg : ((fun k => t (Fin.cast (genTreeBits_cons_eq w leafBits l bs) (Fin.cast rfl k))) ∘
          fun idx : Fin (l * (sub - 1 + 1)) =>
            Fin.natAdd (w + 1) (Fin.cast (by rw [hsub_eq]) idx)) = packWords xs := hpack_eq
      rw [harg]; congr 1; apply Fin.ext; simp [finProdFinEquiv, hsub_eq]
    rcases hpres with ⟨hys_ok, loc, hloc_inj, hloc_val, hloc_surj⟩
    have hchild_val : ∀ i : Fin l, genChild t i ⟨0, genTreeBits_pos w leafBits hl bs⟩ = true →
        genChild t' (loc i) = genChild t i := by
      intro i hi; funext k
      have hk := hchild_eq (loc i) (Fin.cast hsub_eq.symm k)
      have hval := congrFun (hloc_val i hi) (Fin.cast hsub_eq.symm k)
      simpa [xs] using hk.trans hval
    have hchild_surj : ∀ o : Fin (m * hashBuckets r),
        genChild t' o ⟨0, genTreeBits_pos w leafBits hl bs⟩ = true →
        ∃ i : Fin l, genChild t i ⟨0, genTreeBits_pos w leafBits hl bs⟩ = true ∧ loc i = o := by
      intro o ho
      have ho' : unpackWords (ac0Eval (hashCircuit l m (sub - 1) r hg.1 hg.2) (packWords xs)) o 0 =
          true := by have hk := hchild_eq o 0; simpa using hk.symm.trans ho
      exact hloc_surj o ho'
    have hok_t' : GenTreeOK w leafBits hl ((m * hashBuckets r) :: bs) t' := by
      refine ⟨hroot ▸ hok.1, fun o => ?_, fun h0 idx => ?_⟩
      · by_cases ho : genChild t' o ⟨0, genTreeBits_pos w leafBits hl bs⟩ = true
        · obtain ⟨i, hi, rfl⟩ := hchild_surj o ho
          rw [hchild_val i hi]; exact hok.2.1 i
        · have hof : genChild t' o ⟨0, genTreeBits_pos w leafBits hl bs⟩ = false :=
            Bool.eq_false_iff.mpr ho
          refine allFalse_genTreeOK w leafBits hl bs (genChild t' o) fun k => ?_
          have hk := hchild_eq o (Fin.cast hsub_eq.symm k)
          have h0' : unpackWords (ac0Eval (hashCircuit l m (sub - 1) r hg.1 hg.2) (packWords xs))
              o 0 = false := by have := hchild_eq o 0; simpa using this.symm.trans hof
          simpa using hk.trans (hys_ok o h0' (Fin.cast hsub_eq.symm k))
      · have h0t : genRootWord t 0 = false := hroot ▸ h0
        have hall_t : ∀ idx', t idx' = false := hok.2.2 h0t
        refine Fin.addCases (m := w + 1) (n := (m * hashBuckets r) * sub)
          (fun c => ?_) (fun p => ?_) idx
        · change genRootWord t' c = false; rw [hroot]; exact hall_t _
        · obtain ⟨⟨o, k⟩, rfl⟩ := finProdFinEquiv.surjective p
          change genChild t' o k = false
          by_contra hne
          have htrue : genChild t' o k = true := Bool.eq_true_of_not_eq_false hne
          have h0o : genChild t' o ⟨0, genTreeBits_pos w leafBits hl bs⟩ = true := by
            by_contra h0f
            have h0f' : genChild t' o ⟨0, genTreeBits_pos w leafBits hl bs⟩ = false :=
              Bool.eq_false_iff.mpr h0f
            have hk := hchild_eq o (Fin.cast hsub_eq.symm k)
            have h0' : unpackWords (ac0Eval (hashCircuit l m (sub - 1) r hg.1 hg.2) (packWords xs))
                o 0 = false := by have := hchild_eq o 0; simpa using this.symm.trans h0f'
            have hkf : genChild t' o k = false := by simpa using hk.trans (hys_ok o h0' _)
            rw [hkf] at htrue; exact Bool.noConfusion htrue
          obtain ⟨i, hi, _⟩ := hchild_surj o h0o
          have htf := hall_t (Fin.natAdd (w + 1) (finProdFinEquiv (i, ⟨0, hsub⟩)))
          change genChild t i ⟨0, genTreeBits_pos w leafBits hl bs⟩ = false at htf
          rw [htf] at hi; exact Bool.noConfusion hi
    exact ⟨hok_t', hroot, loc, fun i₁ i₂ h1 h2 hEq => hloc_inj h1 h2 hEq, hchild_val, hchild_surj⟩
  · simp only [hhc, RandAC0.hash_μ, RandAC0.hashGenChildren, hpres, ↓reduceIte]
    have hle : ∀ (p : Prop) {inst : Decidable p} (a : ℝ), 0 ≤ a → @ite ℝ p inst 0 a ≤ a :=
      fun _ inst _ ha => by cases inst <;> [exact le_rfl; exact ha]
    exact hle _ _ ENNReal.toReal_nonneg

lemma validPairedTree_of_hashGenChildren {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ThresholdWeighting G} {n : ℕ} {X : HostGraph G Δ n} {H H' : G.Subgraph}
    {w exactFrom l b' : ℕ} {v : V} {rem₁ rem₂ remTop : List V} {tail₁ tail₂ bsTop : List ℕ}
    {ρ : PartialAssign Δ n}
    {t : Fin (genTreeBits w (treeBits w tail₁ + treeBits w tail₂) (l :: bsTop)) → Bool}
    {t' : Fin (genTreeBits w (treeBits w tail₁ + treeBits w tail₂) (b' :: bsTop)) → Bool}
    (hv : ValidPairedTree X H H' w rem₁ rem₂ tail₁ tail₂ ρ exactFrom (v :: remTop) (l :: bsTop) t)
    (hok' : GenTreeOK w (treeBits w tail₁ + treeBits w tail₂)
      (Nat.add_pos_left (treeBits_pos w tail₁) _) (b' :: bsTop) t')
    (hroot : genRootWord t' = genRootWord t)
    (loc : Fin l → Fin b')
    (hval : ∀ i, genChild t i ⟨0, genTreeBits_pos w _ (Nat.add_pos_left (treeBits_pos w tail₁) _)
      bsTop⟩ = true → genChild t' (loc i) = genChild t i)
    (hsurj : ∀ j, genChild t' j ⟨0, genTreeBits_pos w _ (Nat.add_pos_left (treeBits_pos w tail₁) _)
      bsTop⟩ = true → ∃ i, genChild t i ⟨0, genTreeBits_pos w _
      (Nat.add_pos_left (treeBits_pos w tail₁) _) bsTop⟩ = true ∧ loc i = j) :
    ValidPairedTree X H H' w rem₁ rem₂ tail₁ tail₂ ρ exactFrom (v :: remTop) (b' :: bsTop) t' := by
  rcases hv with ⟨_, hrf, hex, hch, huniq, hcomp⟩
  refine ⟨hok', hroot ▸ hrf, hroot ▸ hex, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := hsurj j hj
    rw [hval i hi]; exact hch i hi
  · intro j₁ j₂ hj₁ hj₂ hEq
    obtain ⟨i₁, hi₁, rfl⟩ := hsurj j₁ hj₁
    obtain ⟨i₂, hi₂, rfl⟩ := hsurj j₂ hj₂
    rw [hval i₁ hi₁, hval i₂ hi₂] at hEq
    exact congrArg loc (huniq i₁ i₂ hi₁ hi₂ hEq)
  · intro x hx
    obtain ⟨i, hi, hrx⟩ := hcomp x hx
    exact ⟨loc i, by rw [hval i hi]; exact hi, by rw [hval i hi]; exact hrx⟩

/-- Parallel error bound for `RandAC0.mapGenAtDepth` on a `ValidPairedTree`!
Works uniformly for BOTH top-down matching (`exactFrom = d + 2`) and bottom-up pruning/hashing
(`exactFrom = d + 1 → d`)! -/
theorem RandAC0.mapGenAtDepth_validPaired_failProb_le {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ThresholdWeighting G} {n : ℕ} (hn : 1 ≤ n) {X : HostGraph G Δ n} {H H' : G.Subgraph}
    (d k₁ k₂ : ℕ) (rem₁In rem₂In rem₁Out rem₂Out : List V)
    (tail₁In tail₂In tail₁Out tail₂Out bs bsOut : List ℕ) (rem remOut : List V)
    (hd_rem : d ≤ rem.length) (hd_bs : d ≤ bs.length)
    (R : RandAC0 (genTreeBits (vertWordBits n)
        (treeBits (vertWordBits n) tail₁In + treeBits (vertWordBits n) tail₂In) (bs.drop d))
      (genTreeBits (vertWordBits n)
        (treeBits (vertWordBits n) tail₁Out + treeBits (vertWordBits n) tail₂Out) bsOut))
    (hnull : ∀ u, (∀ k, u k = false) → ∀ ω k, ac0Eval (R.circ ω) u k = false)
    {ε : ℝ} (hε_nn : 0 ≤ ε)
    {ρ : PartialAssign Δ n}
    {t : Fin (genTreeBits (vertWordBits n)
      (treeBits (vertWordBits n) tail₁In + treeBits (vertWordBits n) tail₂In) bs) → Bool}
    (hv : ValidPairedTree X H H' (vertWordBits n) rem₁In rem₂In tail₁In tail₂In ρ
      (d + k₁) rem bs t)
    (hstep : ∀ (ρ' : PartialAssign Δ n)
      (u : Fin (genTreeBits (vertWordBits n)
        (treeBits (vertWordBits n) tail₁In + treeBits (vertWordBits n) tail₂In)
        (bs.drop d)) → Bool),
      (∀ v : V, ρ' v ≠ none ↔ ρ v ≠ none ∨ v ∈ rem.take d) →
      ValidPairedTree X H H' (vertWordBits n) rem₁In rem₂In tail₁In tail₂In ρ' k₁
        (rem.drop d) (bs.drop d) u →
      R.failProb u (fun out =>
        (out ⟨0, genTreeBits_pos (vertWordBits n) _
          (Nat.add_pos_left (treeBits_pos (vertWordBits n) tail₁Out) _) bsOut⟩ = true →
          pairedRootWord out = pairedRootWord u) ∧
        ValidPairedTree X H H' (vertWordBits n) rem₁Out rem₂Out tail₁Out tail₂Out ρ' k₂
          remOut bsOut out) ≤ ε) :
    (R.mapGenAtDepth (vertWordBits n)
      (treeBits (vertWordBits n) tail₁In + treeBits (vertWordBits n) tail₂In)
      (treeBits (vertWordBits n) tail₁Out + treeBits (vertWordBits n) tail₂Out) d bs bsOut).failProb
      t (fun out =>
      (out ⟨0, genTreeBits_pos (vertWordBits n) _
        (Nat.add_pos_left (treeBits_pos (vertWordBits n) tail₁Out) _)
        (bs.take d ++ bsOut)⟩ = true →
        pairedRootWord out = pairedRootWord t) ∧
      ValidPairedTree X H H' (vertWordBits n) rem₁Out rem₂Out tail₁Out tail₂Out ρ (d + k₂)
        (rem.take d ++ remOut) (bs.take d ++ bsOut) out) ≤
      (((bs.take d).prod : ℕ) : ℝ) * ε := by
  let w := vertWordBits n
  induction d generalizing bs rem ρ with
  | zero =>
    simp only [Nat.zero_add, List.take_zero, List.drop_zero, List.nil_append, List.prod_nil,
      Nat.cast_one, one_mul] at hv hstep ⊢
    exact hstep ρ t (fun v => by simp) hv
  | succ d ih =>
    cases rem with
    | nil => simp at hd_rem
    | cons v rem' =>
      cases bs with
      | nil => simp at hd_bs
      | cons b bs' =>
        have hd_rem' : d ≤ rem'.length := by simpa using hd_rem
        have hd_bs' : d ≤ bs'.length := by simpa using hd_bs
        let lIn := treeBits w tail₁In + treeBits w tail₂In
        let lOut := treeBits w tail₁Out + treeBits w tail₂Out
        have hlIn : 0 < lIn := Nat.add_pos_left (treeBits_pos w tail₁In) _
        have hlOut : 0 < lOut := Nat.add_pos_left (treeBits_pos w tail₁Out) _
        let R' : RandAC0 (genTreeBits w lIn (bs'.drop d)) (genTreeBits w lOut bsOut) := R
        let P (i : Fin b)
            (out : Fin (genTreeBits w lOut ((b :: bs').take (d + 1) ++ bsOut)) → Bool) : Prop :=
          if genChild t i ⟨0, genTreeBits_pos w lIn hlIn bs'⟩ = true then
            ∃ x : Fin (partSize Δ n v),
              pairedRootWord (genChild t i) = encodeNatWord w x.val ∧
              ExtendsTo X H (Function.update ρ v (some x)) ∧
              ExtendsTo X H' (Function.update ρ v (some x)) ∧
              (genChild (out : Fin (genTreeBits w lOut (b :: (bs'.take d ++ bsOut))) → Bool) i
                ⟨0, genTreeBits_pos w lOut hlOut (bs'.take d ++ bsOut)⟩ = true →
                pairedRootWord (genChild (out : Fin (genTreeBits w lOut
                  (b :: (bs'.take d ++ bsOut))) → Bool) i) = pairedRootWord (genChild t i)) ∧
              ValidPairedTree X H H' w rem₁Out rem₂Out tail₁Out tail₂Out
                (Function.update ρ v (some x)) (d + k₂)
                (rem'.take d ++ remOut) (bs'.take d ++ bsOut)
                (genChild (out : Fin (genTreeBits w lOut (b :: (bs'.take d ++ bsOut))) → Bool) i)
          else
            ∀ k, genChild (out : Fin (genTreeBits w lOut (b :: (bs'.take d ++ bsOut))) → Bool)
              i k = false
        have hmono :
            (R.mapGenAtDepth w lIn lOut (d + 1) (b :: bs') bsOut).failProb t (fun out =>
              (out ⟨0, genTreeBits_pos w lOut hlOut ((b :: bs').take (d + 1) ++ bsOut)⟩ = true →
                pairedRootWord out = pairedRootWord t) ∧
              ValidPairedTree X H H' w rem₁Out rem₂Out tail₁Out tail₂Out ρ (d + 1 + k₂)
                ((v :: rem').take (d + 1) ++ remOut) ((b :: bs').take (d + 1) ++ bsOut) out) ≤
            (R.mapGenAtDepth w lIn lOut (d + 1) (b :: bs') bsOut).failProb t (fun out =>
              genRootWord (out : Fin (genTreeBits w lOut (b :: (bs'.take d ++ bsOut))) → Bool) =
                genRootWord t ∧ ∀ i : Fin b, P i out) := by
          refine RandAC0.failProb_mono _ t fun out ⟨hroot, hall⟩ => ?_
          refine ⟨fun _ => hroot, ?_⟩
          rcases hv with ⟨hok, hrf, _, _, huniq, hcomp⟩
          have hok_out : GenTreeOK w lOut hlOut (b :: (bs'.take d ++ bsOut)) out := by
            refine ⟨hroot ▸ hok.1, fun i => ?_, fun h0 idx => ?_⟩
            · by_cases hi : genChild t i ⟨0, genTreeBits_pos w lIn hlIn bs'⟩ = true
              · have hpi := hall i; dsimp only [P] at hpi
                simp only [hi, ↓reduceIte] at hpi
                obtain ⟨_, _, _, _, _, hvx⟩ := hpi
                exact validPairedTree_genOK hvx
              · have hpi' : ∀ k, genChild (out : Fin (genTreeBits w lOut
                    (b :: (bs'.take d ++ bsOut))) → Bool) i k = false := by
                  have h := hall i; dsimp only [P] at h; split_ifs at h; exact h
                exact allFalse_genTreeOK w lOut hlOut (bs'.take d ++ bsOut) (genChild out i) hpi'
            · have hall_t := hok.2.2 (hroot ▸ h0)
              refine Fin.addCases (fun c => ?_) (fun p => ?_) idx
              · change genRootWord (out : Fin (genTreeBits w lOut
                  (b :: (bs'.take d ++ bsOut))) → Bool) c = false
                rw [hroot]; exact hall_t _
              · obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective p
                change genChild (out : Fin (genTreeBits w lOut
                  (b :: (bs'.take d ++ bsOut))) → Bool) i k = false
                have hpi := hall i; dsimp only [P] at hpi
                have hif : genChild t i ⟨0, genTreeBits_pos w lIn hlIn bs'⟩ = false := hall_t _
                simp only [hif, Bool.false_eq_true, ↓reduceIte] at hpi; exact hpi k
          refine ⟨hok_out, hroot ▸ hrf, fun h => by omega, ?_, ?_, ?_⟩
          · intro i hi
            have hit : genChild t i ⟨0, genTreeBits_pos w lIn hlIn bs'⟩ = true := by
              by_contra hnt
              have hpi' : ∀ k, genChild (out : Fin (genTreeBits w lOut
                  (b :: (bs'.take d ++ bsOut))) → Bool) i k = false := by
                have h := hall i; dsimp only [P] at h; split_ifs at h; exact h
              rw [hpi' _] at hi; exact Bool.noConfusion hi
            have hpi := hall i; dsimp only [P] at hpi; simp only [hit, ↓reduceIte] at hpi
            obtain ⟨x, hrx, hxH, hxH', hri, hvx⟩ := hpi
            have hsub_eq : d + 1 + k₂ - 1 = d + k₂ := by omega
            rw [hsub_eq]
            exact ⟨x, (hri hi).trans hrx, hxH, hxH', hvx⟩
          · intro i₁ i₂ hi₁ hi₂ hEq
            have h1t : genChild t i₁ ⟨0, genTreeBits_pos w lIn hlIn bs'⟩ = true := by
              by_contra hnt
              have hpi' : ∀ k, genChild (out : Fin (genTreeBits w lOut
                  (b :: (bs'.take d ++ bsOut))) → Bool) i₁ k = false := by
                have h := hall i₁; dsimp only [P] at h; split_ifs at h; exact h
              rw [hpi' _] at hi₁; exact Bool.noConfusion hi₁
            have h2t : genChild t i₂ ⟨0, genTreeBits_pos w lIn hlIn bs'⟩ = true := by
              by_contra hnt
              have hpi' : ∀ k, genChild (out : Fin (genTreeBits w lOut
                  (b :: (bs'.take d ++ bsOut))) → Bool) i₂ k = false := by
                have h := hall i₂; dsimp only [P] at h; split_ifs at h; exact h
              rw [hpi' _] at hi₂; exact Bool.noConfusion hi₂
            have hpi₁ := hall i₁; dsimp only [P] at hpi₁; simp only [h1t, ↓reduceIte] at hpi₁
            have hpi₂ := hall i₂; dsimp only [P] at hpi₂; simp only [h2t, ↓reduceIte] at hpi₂
            obtain ⟨_, _, _, _, hr₁, _⟩ := hpi₁
            obtain ⟨_, _, _, _, hr₂, _⟩ := hpi₂
            rw [hr₁ hi₁, hr₂ hi₂] at hEq
            exact huniq i₁ i₂ h1t h2t hEq
          · intro x hx
            obtain ⟨i, hit, hrx⟩ := hcomp x hx
            have hpi := hall i; dsimp only [P] at hpi; simp only [hit, ↓reduceIte] at hpi
            obtain ⟨x', hrx', _, _, hri, hvx⟩ := hpi
            have hxx : x' = x := Fin.ext (encodeNatWord_inj
              (partSize_lt_two_pow_vertWordBits Δ hn v x')
              (partSize_lt_two_pow_vertWordBits Δ hn v x) (hrx'.symm.trans hrx))
            subst hxx
            have hi_out : genChild (out : Fin (genTreeBits w lOut
                (b :: (bs'.take d ++ bsOut))) → Bool) i
                ⟨0, genTreeBits_pos w lOut hlOut (bs'.take d ++ bsOut)⟩ = true := by
              by_contra hnt
              exact validPairedTree_root_false hvx (Bool.eq_false_iff.mpr hnt) hx
            exact ⟨i, hi_out, (hri hi_out).trans hrx⟩
        have hdrop_root :
            (R.mapGenAtDepth w lIn lOut (d + 1) (b :: bs') bsOut).failProb t (fun out =>
              genRootWord (out : Fin (genTreeBits w lOut (b :: (bs'.take d ++ bsOut))) → Bool) =
                genRootWord t ∧ ∀ i : Fin b, P i out) =
            (R.mapGenAtDepth w lIn lOut (d + 1) (b :: bs') bsOut).failProb t
              (fun out => ∀ i : Fin b, P i out) :=
          RandAC0.failProb_congr _ t fun ω => by
            let ω' : R.Ω := ω
            change (genRootWord (ac0Eval (Papers.lipics_ipec_2019_24.mapGenAtDepth w lIn lOut
                (d + 1) (b :: bs') bsOut (R.circ ω')) t) = genRootWord t ∧ _) ↔ _
            rw [eval_mapGenAtDepth_succ_root]; exact and_iff_right rfl
        have hper_i : ∀ i : Fin b,
            (R.mapGenAtDepth w lIn lOut (d + 1) (b :: bs') bsOut).failProb t (P i) ≤
              (((bs'.take d).prod : ℕ) : ℝ) * ε := by
          intro i
          by_cases hi : genChild t i ⟨0, genTreeBits_pos w lIn hlIn bs'⟩ = true
          · obtain ⟨x, hrx, hxH, hxH', hvx⟩ := hv.2.2.2.1 i hi
            have hsub1 : d + 1 + k₁ - 1 = d + k₁ := by omega
            rw [hsub1] at hvx
            have hstep' : ∀ (ρ' : PartialAssign Δ n)
                (u : Fin (genTreeBits w lIn (bs'.drop d)) → Bool),
                (∀ z : V, ρ' z ≠ none ↔
                  Function.update ρ v (some x) z ≠ none ∨ z ∈ rem'.take d) →
                ValidPairedTree X H H' w rem₁In rem₂In tail₁In tail₂In ρ' k₁
                  (rem'.drop d) (bs'.drop d) u →
                R'.failProb u (fun out =>
                  (out ⟨0, genTreeBits_pos w lOut hlOut bsOut⟩ = true →
                    pairedRootWord out = pairedRootWord u) ∧
                  ValidPairedTree X H H' w rem₁Out rem₂Out tail₁Out tail₂Out ρ' k₂
                    remOut bsOut out) ≤ ε := by
              intro ρ' u hsupp hu
              refine hstep ρ' u (fun z => ?_) hu
              rw [hsupp z]
              by_cases hzv : z = v
              · subst hzv; simp
              · simp [hzv]
            have hih := ih bs' rem' hd_rem' hd_bs' R' hnull hvx hstep'
            refine le_trans ?_ hih
            rw [RandAC0.failProb_eq, RandAC0.failProb_eq]
            refine Finset.sum_le_sum fun ω _ => ?_
            split_ifs with hp hgood hgood
            · exact le_rfl
            · exact ENNReal.toReal_nonneg
            · exfalso
              apply hp
              let ω' : R.Ω := ω
              change P i (ac0Eval (Papers.lipics_ipec_2019_24.mapGenAtDepth w lIn lOut
                (d + 1) (b :: bs') bsOut (R.circ ω')) t)
              dsimp only [P]
              rw [ite_eq_left_iff.mpr fun h => (h hi).elim]
              refine ⟨x, hrx, hxH, hxH', ?_⟩
              have hch := eval_mapGenAtDepth_succ_child w lIn lOut d b bs' bsOut (R.circ ω') t i
              exact hch.symm ▸ hgood
            · exact le_rfl
          · have htf := genTreeOK_bit0_false (hv.1.2.1 i) (Bool.eq_false_iff.mpr hi)
            have hzero : (R.mapGenAtDepth w lIn lOut (d + 1) (b :: bs') bsOut).failProb t (P i) =
                0 := by
              rw [RandAC0.failProb_eq]
              refine Finset.sum_eq_zero fun ω _ => ?_
              split_ifs with hp
              · rfl
              · exfalso
                apply hp
                let ω' : R.Ω := ω
                change P i (ac0Eval (Papers.lipics_ipec_2019_24.mapGenAtDepth w lIn lOut
                  (d + 1) (b :: bs') bsOut (R.circ ω')) t)
                dsimp only [P]
                rw [ite_eq_right_iff.mpr fun h => (hi h).elim]
                intro k
                have hch := eval_mapGenAtDepth_succ_child w lIn lOut d b bs' bsOut (R.circ ω') t i
                exact (congrFun hch k).trans
                  (RandAC0.mapGenAtDepth_allFalse w lIn lOut d bs' bsOut R' hnull
                    (genChild t i) htf ω' k)
            rw [hzero]; exact mul_nonneg (Nat.cast_nonneg _) hε_nn
        calc (R.mapGenAtDepth w lIn lOut (d + 1) (b :: bs') bsOut).failProb t _
            ≤ (R.mapGenAtDepth w lIn lOut (d + 1) (b :: bs') bsOut).failProb t (fun out =>
                genRootWord (out : Fin (genTreeBits w lOut (b :: (bs'.take d ++ bsOut))) → Bool) =
                  genRootWord t ∧ ∀ i : Fin b, P i out) := hmono
          _ = (R.mapGenAtDepth w lIn lOut (d + 1) (b :: bs') bsOut).failProb t
                (fun out => ∀ i : Fin b, P i out) := hdrop_root
          _ ≤ ∑ i : Fin b,
                (R.mapGenAtDepth w lIn lOut (d + 1) (b :: bs') bsOut).failProb t (P i) :=
              RandAC0.failProb_forall_le _ t P
          _ ≤ ∑ _i : Fin b, (((bs'.take d).prod : ℕ) : ℝ) * ε :=
              Finset.sum_le_sum fun i _ => hper_i i
          _ = (((b :: bs').take (d + 1)).prod : ℝ) * ε := by
              simp [List.take_succ_cons, List.prod_cons, Nat.cast_mul, mul_assoc]

end PairedTreeOps

end

end Papers.lipics_ipec_2019_24

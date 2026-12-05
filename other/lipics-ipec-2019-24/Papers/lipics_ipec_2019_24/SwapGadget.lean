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

public import Papers.lipics_ipec_2019_24.TreeOps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6.2 (Part 5): Reordering Tree Representations (Lemma 6.14)

This module formalizes **Lemma 6.14** of Rosenthal (IPEC 2019): given any subgraph `H ≤ G` and
any two vertex orderings `π, π'` of `H`, there is a constant-depth randomized AC⁰ circuit
`reorderRand Δ n H π π'` transforming a valid tree `T(H, π)` into a valid tree `T(H, π')`:

1. **`replaceRootWordCircuit`**: depth-`0`, `0`-wire gadget replacing the root word of a subtree
   while preserving all children verbatim.
2. **`swap2DetCircuit`**: deterministic depth-`≤ 4` circuit swapping the top two levels
   `[v₁, v₂] ++ rem_tail` of a subtree (shape `b₁ :: b₂ :: bs_tail → n₂ :: b₁ :: bs_tail`).
3. **`swap2Rand` & `swapAdjRand`**: randomized depth-`≤ 16` circuit swapping adjacent levels
   `d, d + 1` inside `T(H, π)` to produce `T(H, swapAdj π d)`, with wire count
   `Õ(n^{Δ(H) + 2})` and failure probability `Õ(n^{Δ(H) + 2}) · (1/2)^{rLog n}` on every
   `goodBound G n`-good host graph.
4. **Bubble-sort decomposition (`exists_swapAdj_chain`)** and **Lemma 6.14 (`lemma_6_14`)**:
   composing at most `π.length ^ 2` adjacent swaps yields a circuit of depth `≤ 16 * π.length ^ 2`,
   wire count `Õ(n^{Δ(H) + 2})`, and failure probability `Õ(n^{Δ(H) + 2}) · (1/2)^{rLog n}`.
-/

open SimpleGraph
open Cslib.Circuits
open Cslib.Circuits.Boolean
open scoped BigOperators

namespace Papers.lipics_ipec_2019_24

public section

/-! ### Part 1: Deterministic 2-Level Swap Circuit (`swap2DetCircuit`) -/

section Swap2Det

/-- Pure-wiring circuit replacing the root `(w + 1)`-bit word of a `treeBits w bs` subtree with a
new `(w + 1)`-bit word while leaving all child subtrees unchanged. Depth `= 0`, wires `= 0`. -/
def replaceRootWordCircuit (w : ℕ) : (bs : List ℕ) →
    AC0Circuit ((w + 1) + treeBits w bs) (treeBits w bs)
  | [] => Circuit.wiring Unbounded.signature fun c => Fin.castAdd (w + 1) c
  | b :: bs' =>
      Circuit.wiring Unbounded.signature (fun idx : Fin (w + 1 + b * treeBits w bs') =>
        Fin.addCases
          (fun c : Fin (w + 1) => Fin.castAdd (treeBits w (b :: bs')) c)
          (fun p : Fin (b * treeBits w bs') =>
            Fin.natAdd (w + 1) (Fin.natAdd (w + 1) p))
          idx)

lemma depth_replaceRootWordCircuit (w : ℕ) (bs : List ℕ) :
    (replaceRootWordCircuit w bs).depth = 0 := by
  cases bs <;> exact depth_wiring_eq_zero _

lemma wireCount_replaceRootWordCircuit (w : ℕ) (bs : List ℕ) :
    wireCount (replaceRootWordCircuit w bs) = 0 := by
  cases bs <;> exact wireCount_wiring _

lemma eval_replaceRootWordCircuit_root (w : ℕ) (bs : List ℕ)
    (r : Word w) (sub : Fin (treeBits w bs) → Bool) :
    treeRootWord (ac0Eval (replaceRootWordCircuit w bs) (Fin.append r sub)) = r := by
  cases bs with
  | nil =>
    funext c
    change ((Circuit.wiring Unbounded.signature fun c' : Fin (w + 1) =>
        Fin.castAdd (w + 1) c').eval Unbounded.interpretation (Fin.append r sub)) c = r c
    rw [Circuit.eval_wiring]; exact Fin.append_left r sub c
  | cons b bs' =>
    funext c
    change ((Circuit.wiring Unbounded.signature fun idx : Fin (w + 1 + b * treeBits w bs') =>
        Fin.addCases (fun c' : Fin (w + 1) => Fin.castAdd (treeBits w (b :: bs')) c')
          (fun p : Fin (b * treeBits w bs') => Fin.natAdd (w + 1) (Fin.natAdd (w + 1) p)) idx).eval
        Unbounded.interpretation (Fin.append r sub)) (Fin.castAdd (b * treeBits w bs') c) = r c
    rw [Circuit.eval_wiring]
    dsimp only [Function.comp_apply]
    rw [Fin.addCases_left]
    exact Fin.append_left r sub c

lemma eval_replaceRootWordCircuit_child (w b : ℕ) (bs' : List ℕ)
    (r : Word w) (sub : Fin (treeBits w (b :: bs')) → Bool) (i : Fin b) :
    treeChild (ac0Eval (replaceRootWordCircuit w (b :: bs')) (Fin.append r sub)) i =
      treeChild sub i := by
  funext k
  change ((Circuit.wiring Unbounded.signature fun idx : Fin (w + 1 + b * treeBits w bs') =>
      Fin.addCases (fun c' : Fin (w + 1) => Fin.castAdd (treeBits w (b :: bs')) c')
        (fun p : Fin (b * treeBits w bs') => Fin.natAdd (w + 1) (Fin.natAdd (w + 1) p)) idx).eval
      Unbounded.interpretation (Fin.append r sub))
      (Fin.natAdd (w + 1) (finProdFinEquiv (i, k))) = _
  rw [Circuit.eval_wiring]
  dsimp only [Function.comp_apply]
  rw [Fin.addCases_right]
  exact Fin.append_right r sub (Fin.natAdd (w + 1) (finProdFinEquiv (i, k)))

/-- Root-word bit index inside `Fin (treeBits w bs)`. -/
@[expose] def rootWordBitIdx (w : ℕ) : (bs : List ℕ) → Fin (w + 1) → Fin (treeBits w bs)
  | [], c => c
  | _ :: _, c => Fin.castAdd _ c

/-- Deterministic depth-`≤ 4` circuit swapping the top two levels of a tree:
input shape `b₁ :: b₂ :: bs_tail` (vertices `v₁, v₂`), output shape `n₂ :: b₁ :: bs_tail`
(vertices `v₂, v₁`, where `n₂ = partSize Δ n v₂`). -/
def swap2DetCircuit (w b₁ b₂ n₂ : ℕ) (bs_tail : List ℕ) :
    AC0Circuit (treeBits w (b₁ :: b₂ :: bs_tail)) (treeBits w (n₂ :: b₁ :: bs_tail)) :=
  let subBits := treeBits w bs_tail
  let inBits := w + 1 + b₁ * (w + 1 + b₂ * subBits)
  let rootWire : AC0Circuit inBits (w + 1) :=
    Circuit.wiring Unbounded.signature fun c => Fin.castAdd (b₁ * (w + 1 + b₂ * subBits)) c
  -- Extract root word of child `i` from `t`:
  let wireChildRoot (i : Fin b₁) : AC0Circuit inBits (w + 1) :=
    Circuit.wiring Unbounded.signature fun c =>
      Fin.natAdd (w + 1) (finProdFinEquiv (i, Fin.castAdd (b₂ * subBits) c))
  -- Extract grandchild `(i, j)` (full `subBits` bits) from `t`:
  let wireGrand (i : Fin b₁) (j : Fin b₂) : AC0Circuit inBits subBits :=
    Circuit.wiring Unbounded.signature fun k =>
      Fin.natAdd (w + 1)
        (finProdFinEquiv (i, Fin.natAdd (w + 1) (finProdFinEquiv (j, k))))
  -- Extract root word of grandchild `(i, j)` from `t`:
  let wireGrandRoot (i : Fin b₁) (j : Fin b₂) : AC0Circuit inBits (w + 1) :=
    Circuit.wiring Unbounded.signature fun c =>
      Fin.natAdd (w + 1)
        (finProdFinEquiv (i, Fin.natAdd (w + 1) (finProdFinEquiv (j, rootWordBitIdx w bs_tail c))))
  -- For each `y : Fin n₂`, first compute all `b₁ * b₂` match flags `flags y` (depth ≤ 2),
  -- then build the level-0 child subtree for `y` from `flags y ++ t` (depth ≤ 2).
  let childY (y : Fin n₂) : AC0Circuit inBits (w + 1 + b₁ * subBits) :=
    let flagsY : AC0Circuit inBits (b₁ * b₂) :=
      Circuit.pi fun ij : Fin (b₁ * b₂) =>
        let p := finProdFinEquiv.symm ij
        (eqConstWordCircuit w (encodeNatWord w y.val)).comp (wireGrandRoot p.1 p.2)
    let idIn : AC0Circuit inBits inBits := Circuit.wiring Unbounded.signature id
    let stage1 : AC0Circuit inBits (b₁ * b₂ + inBits) := flagsY.append idIn
    let extBits := b₁ * b₂ + inBits
    let hasY : AC0Circuit extBits 1 :=
      orCircuit fun ij : Fin (b₁ * b₂) => Fin.castAdd inBits ij
    let rootY : AC0Circuit extBits (w + 1) :=
      (maskBitsCircuit (w + 1)).comp
        (hasY.append (constBitsCircuit extBits (w + 1) (encodeNatWord w y.val)))
    let grandOut (i : Fin b₁) : AC0Circuit extBits subBits :=
      let hasPair : AC0Circuit extBits 1 :=
        orCircuit fun j : Fin b₂ => Fin.castAdd inBits (finProdFinEquiv (i, j))
      let grandRoot : AC0Circuit extBits (w + 1) :=
        (maskBitsCircuit (w + 1)).comp
          (hasPair.append ((wireChildRoot i).comp
            (Circuit.wiring Unbounded.signature fun k => Fin.natAdd (b₁ * b₂) k)))
      let selFlags : AC0Circuit extBits b₂ :=
        Circuit.wiring Unbounded.signature fun j => Fin.castAdd inBits (finProdFinEquiv (i, j))
      let packedGrands : AC0Circuit extBits (b₂ * subBits) :=
        stackCircuits fun j : Fin b₂ =>
          (wireGrand i j).comp
            (Circuit.wiring Unbounded.signature fun k => Fin.natAdd (b₁ * b₂) k)
      let selSub : AC0Circuit extBits subBits :=
        (selectOrBitsCircuit b₂ subBits).comp (selFlags.append packedGrands)
      (replaceRootWordCircuit w bs_tail).comp (grandRoot.append selSub)
    let stage2 : AC0Circuit extBits (w + 1 + b₁ * subBits) :=
      rootY.append (stackCircuits grandOut)
    stage2.comp stage1
  rootWire.append (stackCircuits (p := w + 1 + b₁ * subBits) childY)

lemma depth_swap2DetCircuit_le (w b₁ b₂ n₂ : ℕ) (bs_tail : List ℕ) :
    (swap2DetCircuit w b₁ b₂ n₂ bs_tail).depth ≤ 4 := by
  change ((Circuit.wiring Unbounded.signature fun c : Fin (w + 1) =>
      Fin.castAdd (b₁ * (w + 1 + b₂ * treeBits w bs_tail)) c).append
      (stackCircuits (p := w + 1 + b₁ * treeBits w bs_tail) _)).depth ≤ 4
  refine (Circuit.depth_append_le _ _).trans (max_le ?_ ?_)
  · rw [depth_wiring_eq_zero]; omega
  · refine depth_stackCircuits_le _ fun y => ?_
    refine (Circuit.depth_comp_le _ _).trans ?_
    refine (Nat.add_le_add (b := 2) (d := 2) ?_ ?_).trans (by omega)
    · refine (Circuit.depth_append_le _ _).trans (max_le ?_ ?_)
      · refine (Circuit.depth_comp_le _ _).trans ?_
        refine (Nat.add_le_add (b := 1) (d := 1) (depth_maskBitsCircuit_le (w + 1)) ?_).trans
          (by omega)
        exact (Circuit.depth_append_le _ _).trans
          (max_le (depth_orCircuit _).le (depth_constBitsCircuit_le _ _ _))
      · refine depth_stackCircuits_le _ fun i => ?_
        refine (Circuit.depth_comp_le _ _).trans ?_
        rw [depth_replaceRootWordCircuit, Nat.zero_add]
        refine (Circuit.depth_append_le _ _).trans (max_le ?_ ?_)
        · refine (Circuit.depth_comp_le _ _).trans ?_
          refine (Nat.add_le_add (b := 1) (d := 1) (depth_maskBitsCircuit_le (w + 1)) ?_).trans
            (by omega)
          refine (Circuit.depth_append_le _ _).trans (max_le (depth_orCircuit _).le ?_)
          refine (Circuit.depth_comp_le _ _).trans ?_
          rw [depth_wiring_eq_zero, depth_wiring_eq_zero]; omega
        · refine (Circuit.depth_comp_le _ _).trans ?_
          refine (Nat.add_le_add (b := 2) (d := 0)
            (depth_selectOrBitsCircuit_le b₂ (treeBits w bs_tail)) ?_).trans (by omega)
          refine (Circuit.depth_append_le _ _).trans (max_le (depth_wiring_eq_zero _).le ?_)
          refine depth_stackCircuits_le _ fun j => ?_
          refine (Circuit.depth_comp_le _ _).trans ?_
          rw [depth_wiring_eq_zero, depth_wiring_eq_zero]
    · refine (Circuit.depth_append_le _ _).trans (max_le ?_ ?_)
      · refine Circuit.depth_pi_le _ fun ij => ?_
        refine (Circuit.depth_comp_le _ _).trans ?_
        rw [depth_wiring_eq_zero, Nat.add_zero]
        exact depth_eqConstWordCircuit_le w _
      · rw [depth_wiring_eq_zero]; omega

lemma wireCount_swap2DetCircuit_le (w b₁ b₂ n₂ : ℕ) (bs_tail : List ℕ) :
    wireCount (swap2DetCircuit w b₁ b₂ n₂ bs_tail) ≤
      10 * n₂ * (b₁ + 1) * (b₂ + 1) * treeBits w bs_tail := by
  change wireCount ((Circuit.wiring Unbounded.signature fun c : Fin (w + 1) =>
      Fin.castAdd (b₁ * (w + 1 + b₂ * treeBits w bs_tail)) c).append
      (stackCircuits (p := w + 1 + b₁ * treeBits w bs_tail) _)) ≤ _
  rw [wireCount_append, wireCount_wiring, Nat.zero_add, wireCount_stackCircuits]
  have hw_le : w + 1 ≤ treeBits w bs_tail := by
    cases bs_tail <;> simp
  refine (Finset.sum_le_sum fun y _ =>
      show wireCount _ ≤ 10 * (b₁ + 1) * (b₂ + 1) * treeBits w bs_tail from ?_).trans
      (by simp; ring_nf; exact le_rfl)
  simp only [wireCount_comp, wireCount_append, wireCount_wiring, wireCount_pi,
    wireCount_maskBitsCircuit, wireCount_orCircuit, wireCount_constBitsCircuit,
    wireCount_stackCircuits, add_zero]
  have hflags : ∑ _ij : Fin (b₁ * b₂),
      (0 + wireCount (eqConstWordCircuit w (encodeNatWord w y.val))) ≤
      b₁ * b₂ * (2 * (w + 1)) := by
    calc ∑ _ij : Fin (b₁ * b₂), _
        ≤ ∑ _ij : Fin (b₁ * b₂), (2 * (w + 1)) := Finset.sum_le_sum fun _ _ => by
          rw [Nat.zero_add]; exact wireCount_eqConstWordCircuit_le w _
      _ = b₁ * b₂ * (2 * (w + 1)) := by simp
  have hgrands : ∑ _i : Fin b₁,
      (b₂ + 2 * (w + 1) + (0 + ∑ _j : Fin b₂, 0 +
          wireCount (selectOrBitsCircuit b₂ (treeBits w bs_tail))) +
        wireCount (replaceRootWordCircuit w bs_tail)) ≤
      b₁ * (2 * (w + 1) + b₂ + 3 * b₂ * treeBits w bs_tail) := by
    simp only [wireCount_replaceRootWordCircuit, Finset.sum_const_zero, add_zero, zero_add,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hs := wireCount_selectOrBitsCircuit b₂ (treeBits w bs_tail)
    exact Nat.mul_le_mul_left _ (by omega)
  have hsub_pos : 1 ≤ treeBits w bs_tail := treeBits_pos w bs_tail
  have h1 : b₁ * b₂ * (2 * (w + 1)) ≤ 2 * (b₁ * b₂ * treeBits w bs_tail) := by
    calc b₁ * b₂ * (2 * (w + 1)) ≤ b₁ * b₂ * (2 * treeBits w bs_tail) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = 2 * (b₁ * b₂ * treeBits w bs_tail) := by ring
  have h2 : b₁ * b₂ ≤ b₁ * b₂ * treeBits w bs_tail := Nat.le_mul_of_pos_right _ hsub_pos
  have h3 : 2 * (w + 1) ≤ 2 * treeBits w bs_tail := by omega
  have hb2 : b₂ ≤ b₂ * treeBits w bs_tail := Nat.le_mul_of_pos_right _ hsub_pos
  have h4 : b₁ * (2 * (w + 1) + b₂ + 3 * b₂ * treeBits w bs_tail) ≤
      2 * (b₁ * treeBits w bs_tail) + 4 * (b₁ * b₂ * treeBits w bs_tail) := by
    calc b₁ * (2 * (w + 1) + b₂ + 3 * b₂ * treeBits w bs_tail)
        ≤ b₁ * (2 * treeBits w bs_tail + b₂ * treeBits w bs_tail + 3 * b₂ * treeBits w bs_tail) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = 2 * (b₁ * treeBits w bs_tail) + 4 * (b₁ * b₂ * treeBits w bs_tail) := by ring
  have h5 : 10 * (b₁ + 1) * (b₂ + 1) * treeBits w bs_tail =
      10 * (b₁ * b₂ * treeBits w bs_tail) + 10 * (b₁ * treeBits w bs_tail) +
        10 * (b₂ * treeBits w bs_tail) + 10 * treeBits w bs_tail := by ring
  omega

private def swap2FlagsVal (w b₁ b₂ n₂ : ℕ) (bs_tail : List ℕ)
    (t : Fin (treeBits w (b₁ :: b₂ :: bs_tail)) → Bool) (y : Fin n₂) : Fin (b₁ * b₂) → Bool :=
  fun ij =>
    let t0 : Fin (w + 1 + b₁ * (w + 1 + b₂ * treeBits w bs_tail)) → Bool := t
    ac0Eval ((eqConstWordCircuit w (encodeNatWord w y.val)).comp
      (Circuit.wiring Unbounded.signature fun c' =>
        Fin.natAdd (w + 1) (finProdFinEquiv ((finProdFinEquiv.symm ij).1,
          Fin.natAdd (w + 1) (finProdFinEquiv ((finProdFinEquiv.symm ij).2,
            rootWordBitIdx w bs_tail c')))))) t0 0

private lemma eval_swap2DetCircuit_grandchild (w b₁ b₂ n₂ : ℕ) (bs_tail : List ℕ)
    (t : Fin (treeBits w (b₁ :: b₂ :: bs_tail)) → Bool) (y : Fin n₂) (i : Fin b₁) :
    let inB := w + 1 + b₁ * (w + 1 + b₂ * treeBits w bs_tail)
    let t0 : Fin inB → Bool := t
    let extVal : Fin (b₁ * b₂ + inB) → Bool := Fin.append (swap2FlagsVal w b₁ b₂ n₂ bs_tail t y) t0
    let grRootVal : Word w := ac0Eval ((maskBitsCircuit (w + 1)).comp
      ((orCircuit fun j : Fin b₂ =>
          Fin.castAdd inB (finProdFinEquiv (i, j))).append
        ((Circuit.wiring Unbounded.signature fun c' =>
            Fin.natAdd (w + 1) (finProdFinEquiv (i, Fin.castAdd (b₂ * treeBits w bs_tail) c'))).comp
          (Circuit.wiring Unbounded.signature fun k' => Fin.natAdd (b₁ * b₂) k')))) extVal
    let grSubVal : Fin (treeBits w bs_tail) → Bool := ac0Eval
      ((selectOrBitsCircuit b₂ (treeBits w bs_tail)).comp
        ((Circuit.wiring Unbounded.signature fun j : Fin b₂ =>
            Fin.castAdd inB (finProdFinEquiv (i, j))).append
          (stackCircuits fun j : Fin b₂ =>
            (Circuit.wiring Unbounded.signature fun k' =>
              Fin.natAdd (w + 1) (finProdFinEquiv (i,
                Fin.natAdd (w + 1) (finProdFinEquiv (j, k'))))).comp
              (Circuit.wiring Unbounded.signature fun k' => Fin.natAdd (b₁ * b₂) k')))) extVal
    treeChild (treeChild (ac0Eval (swap2DetCircuit w b₁ b₂ n₂ bs_tail) t) y) i =
      ac0Eval (replaceRootWordCircuit w bs_tail) (Fin.append grRootVal grSubVal) := by
  intro inB t0 extVal grRootVal grSubVal
  funext k
  change ((Circuit.wiring Unbounded.signature fun c' : Fin (w + 1) =>
      Fin.castAdd (b₁ * (w + 1 + b₂ * treeBits w bs_tail)) c').append (stackCircuits _)).eval
      Unbounded.interpretation t0 (Fin.natAdd (w + 1) (finProdFinEquiv (y,
        Fin.natAdd (w + 1) (finProdFinEquiv (i, k))))) = _
  rw [Circuit.eval_append, Fin.append_right]
  change ac0Eval (stackCircuits _) t0 (finProdFinEquiv (y,
    Fin.natAdd (w + 1) (finProdFinEquiv (i, k)))) = _
  rw [eval_stackCircuits]
  simp only [Circuit.eval_comp, Circuit.eval_append, Fin.append_right]
  change ac0Eval (stackCircuits _) _ (finProdFinEquiv (i, k)) = _
  rw [eval_stackCircuits]
  have hfl :
      (Circuit.pi fun ij : Fin (b₁ * b₂) =>
        (eqConstWordCircuit w (encodeNatWord w y.val)).comp
          (Circuit.wiring Unbounded.signature fun c =>
            Fin.natAdd (w + 1) (finProdFinEquiv ((finProdFinEquiv.symm ij).1,
              Fin.natAdd (w + 1) (finProdFinEquiv ((finProdFinEquiv.symm ij).2,
                rootWordBitIdx w bs_tail c)))))).eval Unbounded.interpretation t0 =
      swap2FlagsVal w b₁ b₂ n₂ bs_tail t y :=
    Circuit.eval_pi _ _
  have hid : (Circuit.wiring Unbounded.signature (id : Fin inB → Fin inB)).eval
      Unbounded.interpretation t0 = t0 :=
    Circuit.eval_wiring _ _ _
  simp only [grRootVal, grSubVal, extVal, Circuit.eval_comp, Circuit.eval_append, hfl, hid]
  rfl

/-- Helper: root, child, and grandchild root words of `swap2DetCircuit`. -/
private lemma eval_swap2DetCircuit_parts (w b₁ b₂ n₂ : ℕ) (bs_tail : List ℕ)
    (t : Fin (treeBits w (b₁ :: b₂ :: bs_tail)) → Bool) :
    let out := ac0Eval (swap2DetCircuit w b₁ b₂ n₂ bs_tail) t
    treeRootWord out = treeRootWord t ∧
    (∀ (y : Fin n₂) (c : Fin (w + 1)),
      treeRootWord (treeChild out y) c =
        (decide (∃ (i : Fin b₁) (j : Fin b₂),
          treeRootWord (treeChild (treeChild t i) j) = encodeNatWord w y.val) &&
          encodeNatWord w y.val c)) ∧
    (∀ (y : Fin n₂) (i : Fin b₁) (c : Fin (w + 1)),
      treeRootWord (treeChild (treeChild out y) i) c =
        (decide (∃ j : Fin b₂,
          treeRootWord (treeChild (treeChild t i) j) = encodeNatWord w y.val) &&
          treeRootWord (treeChild t i) c)) := by
  let out := ac0Eval (swap2DetCircuit w b₁ b₂ n₂ bs_tail) t
  let inB := w + 1 + b₁ * (w + 1 + b₂ * treeBits w bs_tail)
  let t0 : Fin inB → Bool := t
  have hgrandRoot : ∀ (i : Fin b₁) (j : Fin b₂) (c : Fin (w + 1)),
      t0 (Fin.natAdd (w + 1) (finProdFinEquiv (i, Fin.natAdd (w + 1) (finProdFinEquiv (j,
        rootWordBitIdx w bs_tail c))))) =
      treeRootWord (treeChild (treeChild t i) j) c := by
    intro i j c; cases bs_tail <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · funext c
    change ((Circuit.wiring Unbounded.signature fun c' : Fin (w + 1) =>
        Fin.castAdd (b₁ * (w + 1 + b₂ * treeBits w bs_tail)) c').append _).eval
        Unbounded.interpretation t0 (Fin.castAdd (n₂ * (w + 1 + b₁ * treeBits w bs_tail)) c) =
      t0 (Fin.castAdd (b₁ * (w + 1 + b₂ * treeBits w bs_tail)) c)
    rw [Circuit.eval_append, Fin.append_left, Circuit.eval_wiring]; rfl
  · intro y c
    change ((Circuit.wiring Unbounded.signature fun c' : Fin (w + 1) =>
        Fin.castAdd (b₁ * (w + 1 + b₂ * treeBits w bs_tail)) c').append (stackCircuits _)).eval
        Unbounded.interpretation t0 (Fin.natAdd (w + 1) (finProdFinEquiv (y,
          Fin.castAdd (b₁ * treeBits w bs_tail) c))) = _
    rw [Circuit.eval_append, Fin.append_right]
    change ac0Eval (stackCircuits (p := w + 1 + b₁ * treeBits w bs_tail) _) t0 (finProdFinEquiv (y,
      Fin.castAdd (b₁ * treeBits w bs_tail) c)) = _
    rw [eval_stackCircuits]
    simp only [Circuit.eval_comp, Circuit.eval_append, Fin.append_left]
    change ac0Eval (maskBitsCircuit (w + 1)) (Fin.append (ac0Eval (orCircuit _) _)
      (ac0Eval (constBitsCircuit _ (w + 1) (encodeNatWord w y.val)) _)) c = _
    rw [show ac0Eval (orCircuit _) _ = fun _ : Fin 1 => ac0Eval (orCircuit _) _ 0 from
      funext fun idx => by rw [Fin.eq_zero idx]]
    rw [eval_maskBitsCircuit, eval_orCircuit, eval_constBitsCircuit]
    congr 1
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    constructor
    · rintro ⟨ij, hij⟩
      simp only [Fin.append_left, Circuit.eval_pi, Circuit.eval_comp] at hij
      change ac0Eval (eqConstWordCircuit w (encodeNatWord w y.val)) _ 0 = true at hij
      rw [eval_eqConstWordCircuit, decide_eq_true_iff] at hij
      refine ⟨(finProdFinEquiv.symm ij).1, (finProdFinEquiv.symm ij).2, ?_⟩
      funext k; have hk := congrFun hij k
      simp only [Circuit.eval_wiring, Function.comp_apply] at hk
      rwa [hgrandRoot] at hk
    · rintro ⟨i, j, hij⟩
      refine ⟨finProdFinEquiv (i, j), ?_⟩
      simp only [Fin.append_left, Circuit.eval_pi, Circuit.eval_comp]
      change ac0Eval (eqConstWordCircuit w (encodeNatWord w y.val)) _ 0 = true
      rw [eval_eqConstWordCircuit, decide_eq_true_iff]
      funext k
      simp only [Circuit.eval_wiring, Function.comp_apply, Equiv.symm_apply_apply]
      rw [hgrandRoot]; exact congrFun hij k
  · intro y i c
    rw [eval_swap2DetCircuit_grandchild, eval_replaceRootWordCircuit_root]
    let flagsVal := swap2FlagsVal w b₁ b₂ n₂ bs_tail t y
    have hfl : ∀ j : Fin b₂, flagsVal (finProdFinEquiv (i, j)) =
        decide (treeRootWord (treeChild (treeChild t i) j) = encodeNatWord w y.val) := fun j => by
      dsimp only [flagsVal, swap2FlagsVal]
      change ((eqConstWordCircuit w (encodeNatWord w y.val)).comp _).eval
        Unbounded.interpretation t0 0 = _
      rw [Circuit.eval_comp]
      change ac0Eval (eqConstWordCircuit w (encodeNatWord w y.val)) _ 0 = _
      rw [eval_eqConstWordCircuit]
      congr 1; apply propext; constructor
      · intro h; funext k; have hk := congrFun h k
        simp only [Circuit.eval_wiring, Function.comp_apply, Equiv.symm_apply_apply] at hk
        rwa [hgrandRoot] at hk
      · intro h; funext k
        simp only [Circuit.eval_wiring, Function.comp_apply, Equiv.symm_apply_apply]
        rw [hgrandRoot]; exact congrFun h k
    change ac0Eval ((maskBitsCircuit (w + 1)).comp _) (Fin.append flagsVal t0) c = _
    simp only [Circuit.eval_comp, Circuit.eval_append]
    change ac0Eval (maskBitsCircuit (w + 1)) (Fin.append (ac0Eval (orCircuit _)
        (Fin.append flagsVal t0)) _) c = _
    rw [show ac0Eval (orCircuit _) (Fin.append flagsVal t0) =
        fun _ : Fin 1 => ac0Eval (orCircuit _) (Fin.append flagsVal t0) 0 from
      funext fun idx => by rw [Fin.eq_zero idx]]
    rw [eval_maskBitsCircuit, eval_orCircuit]
    simp only [inB, Fin.append_left, hfl, decide_eq_true_iff]
    congr 1
    rw [Circuit.eval_wiring, Circuit.eval_wiring]
    exact Fin.append_right flagsVal t0 _

private lemma eval_swap2DetCircuit_tail (w b₁ b₂ n₂ b₃ : ℕ) (bs₃ : List ℕ)
    (t : Fin (treeBits w (b₁ :: b₂ :: b₃ :: bs₃)) → Bool)
    (y : Fin n₂) (i : Fin b₁) (idx : Fin b₃) (k : Fin (treeBits w bs₃)) :
    treeChild (treeChild (treeChild (ac0Eval (swap2DetCircuit w b₁ b₂ n₂ (b₃ :: bs₃)) t) y) i)
        idx k =
      decide (∃ j : Fin b₂,
        treeRootWord (treeChild (treeChild t i) j) = encodeNatWord w y.val ∧
        treeChild (treeChild (treeChild t i) j) idx k = true) := by
  let bs_tail := b₃ :: bs₃
  let inB := w + 1 + b₁ * (w + 1 + b₂ * treeBits w bs_tail)
  let t0 : Fin inB → Bool := t
  let flagsVal := swap2FlagsVal w b₁ b₂ n₂ bs_tail t y
  let extVal : Fin (b₁ * b₂ + inB) → Bool := Fin.append flagsVal t0
  have hchild := eval_swap2DetCircuit_grandchild w b₁ b₂ n₂ (b₃ :: bs₃) t y i
  change treeChild (treeChild (treeChild (ac0Eval (swap2DetCircuit w b₁ b₂ n₂ (b₃ :: bs₃)) t) y) i)
      idx k = _
  rw [hchild, eval_replaceRootWordCircuit_child]
  rw [treeChild_apply]
  have hpack :
      ac0Eval (stackCircuits fun j : Fin b₂ =>
        (Circuit.wiring Unbounded.signature fun m =>
          Fin.natAdd (w + 1)
            (finProdFinEquiv (i, Fin.natAdd (w + 1) (finProdFinEquiv (j, m))))).comp
          (Circuit.wiring Unbounded.signature fun m => Fin.natAdd (b₁ * b₂) m))
        (Fin.append flagsVal t0) =
      fun p => treeChild (treeChild t i) (finProdFinEquiv.symm p).1
        (finProdFinEquiv.symm p).2 := by
    funext p
    obtain ⟨⟨j, m⟩, rfl⟩ := finProdFinEquiv.surjective p
    rw [eval_stackCircuits]
    simp only [Circuit.eval_comp, Circuit.eval_wiring, Function.comp_apply,
      Equiv.symm_apply_apply, treeChild_apply, t0]
    exact Fin.append_right flagsVal t _
  have hsel : (Circuit.wiring Unbounded.signature fun j : Fin b₂ =>
        Fin.castAdd inB (finProdFinEquiv (i, j))).eval Unbounded.interpretation
      (Fin.append flagsVal t0) = fun j => flagsVal (finProdFinEquiv (i, j)) := by
    funext j; simp [Circuit.eval_wiring]
  have hcomp_eq :
      ac0Eval ((selectOrBitsCircuit b₂ (treeBits w bs_tail)).comp
        ((Circuit.wiring Unbounded.signature fun j : Fin b₂ =>
            Fin.castAdd inB (finProdFinEquiv (i, j))).append
          (stackCircuits fun j : Fin b₂ =>
            (Circuit.wiring Unbounded.signature fun m =>
              Fin.natAdd (w + 1)
                (finProdFinEquiv (i, Fin.natAdd (w + 1) (finProdFinEquiv (j, m))))).comp
              (Circuit.wiring Unbounded.signature fun m => Fin.natAdd (b₁ * b₂) m))))
        (Fin.append flagsVal t0) (Fin.natAdd (w + 1) (finProdFinEquiv (idx, k))) =
      ac0Eval (selectOrBitsCircuit b₂ (treeBits w bs_tail))
        (Fin.append (fun j => flagsVal (finProdFinEquiv (i, j)))
          (fun p => treeChild (treeChild t i) (finProdFinEquiv.symm p).1
            (finProdFinEquiv.symm p).2))
        (Fin.natAdd (w + 1) (finProdFinEquiv (idx, k))) := by
    simp only [ac0Eval_eq, Circuit.eval_comp, Circuit.eval_append, hsel]
    exact congrFun (congrArg (Circuit.eval (selectOrBitsCircuit b₂ (treeBits w bs_tail))
      Unbounded.interpretation) (congrArg (Fin.append _) hpack)) _
  rw [hcomp_eq]
  rw [eval_selectOrBitsCircuit b₂ (treeBits w bs_tail)
    (fun j => flagsVal (finProdFinEquiv (i, j)))
    (fun j => treeChild (treeChild t i) j)
    (Fin.natAdd (w + 1) (finProdFinEquiv (idx, k)))]
  have hfl : ∀ j : Fin b₂, flagsVal (finProdFinEquiv (i, j)) =
      decide (treeRootWord (treeChild (treeChild t i) j) = encodeNatWord w y.val) := fun j => by
    dsimp only [flagsVal]
    let t1 : Fin (w + 1 + b₁ * (w + 1 + b₂ * treeBits w bs_tail)) → Bool := t
    change ((eqConstWordCircuit w (encodeNatWord w y.val)).comp
      (Circuit.wiring Unbounded.signature fun c' =>
        Fin.natAdd (w + 1) (finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv (i, j))).1,
          Fin.natAdd (w + 1) (finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv (i, j))).2,
            rootWordBitIdx w bs_tail c')))))).eval Unbounded.interpretation t1 0 = _
    rw [Circuit.eval_comp]
    change ac0Eval (eqConstWordCircuit w (encodeNatWord w y.val)) _ 0 = _
    rw [eval_eqConstWordCircuit]
    congr 1; apply propext; constructor
    · intro h; funext c; have hc := congrFun h c
      simp only [Circuit.eval_wiring, Function.comp_apply, Equiv.symm_apply_apply] at hc
      exact hc
    · intro h; funext c
      simp only [Circuit.eval_wiring, Function.comp_apply, Equiv.symm_apply_apply]
      exact congrFun h c
  simp only [hfl, decide_eq_true_iff, treeChild_apply]; rfl

/-- `swap2DetCircuit` maps the all-false tree to the all-false tree deterministically. -/
lemma eval_swap2DetCircuit_allFalse (w b₁ b₂ n₂ : ℕ) (bs_tail : List ℕ)
    (t : Fin (treeBits w (b₁ :: b₂ :: bs_tail)) → Bool) (ht : ∀ k, t k = false)
    (idx : Fin (treeBits w (n₂ :: b₁ :: bs_tail))) :
    ac0Eval (swap2DetCircuit w b₁ b₂ n₂ bs_tail) t idx = false := by
  obtain ⟨hroot, hchY, hgrRoot⟩ := eval_swap2DetCircuit_parts w b₁ b₂ n₂ bs_tail t
  have hnomatch : ∀ (y : Fin n₂) (i : Fin b₁) (j : Fin b₂),
      treeRootWord (treeChild (treeChild t i) j) ≠ encodeNatWord w y.val := by
    intro y i j hEq
    have h0 := congrFun hEq 0
    rw [treeRootWord_bit0, encodeNatWord_zero] at h0
    have hf : treeChild (treeChild t i) j ⟨0, treeBits_pos w bs_tail⟩ = false := ht _
    rw [hf] at h0; exact Bool.noConfusion h0
  refine Fin.addCases (fun c => ?_) (fun p => ?_) idx
  · change treeRootWord (ac0Eval (swap2DetCircuit w b₁ b₂ n₂ bs_tail) t) c = false
    rw [hroot]; exact ht _
  · obtain ⟨⟨y, k⟩, rfl⟩ := finProdFinEquiv.surjective p
    change treeChild (ac0Eval (swap2DetCircuit w b₁ b₂ n₂ bs_tail) t) y k = false
    refine Fin.addCases (fun c => ?_) (fun q => ?_) k
    · change treeRootWord (treeChild (ac0Eval (swap2DetCircuit w b₁ b₂ n₂ bs_tail) t) y) c = false
      rw [hchY y c]
      have hf : decide (∃ i j, treeRootWord (treeChild (treeChild t i) j) =
          encodeNatWord w y.val) = false :=
        decide_eq_false (by rintro ⟨i, j, h⟩; exact hnomatch y i j h)
      rw [hf]; rfl
    · obtain ⟨⟨i, m⟩, rfl⟩ := finProdFinEquiv.surjective q
      change treeChild (treeChild (ac0Eval (swap2DetCircuit w b₁ b₂ n₂ bs_tail) t) y) i m = false
      cases bs_tail with
      | nil =>
        change treeRootWord (treeChild (treeChild (ac0Eval (swap2DetCircuit w b₁ b₂ n₂ []) t) y) i)
          m = false
        rw [hgrRoot y i m]
        have hf : decide (∃ j, treeRootWord (treeChild (treeChild t i) j) =
            encodeNatWord w y.val) = false :=
          decide_eq_false (by rintro ⟨j, h⟩; exact hnomatch y i j h)
        rw [hf]; rfl
      | cons b₃ bs₃ =>
        refine Fin.addCases (fun c => ?_) (fun r => ?_) m
        · change treeRootWord (treeChild (treeChild (ac0Eval
            (swap2DetCircuit w b₁ b₂ n₂ (b₃ :: bs₃)) t) y) i) c = false
          rw [hgrRoot y i c]
          have hf : decide (∃ j, treeRootWord (treeChild (treeChild t i) j) =
              encodeNatWord w y.val) = false :=
            decide_eq_false (by rintro ⟨j, h⟩; exact hnomatch y i j h)
          rw [hf]; rfl
        · obtain ⟨⟨idx', k'⟩, rfl⟩ := finProdFinEquiv.surjective r
          change treeChild (treeChild (treeChild (ac0Eval
            (swap2DetCircuit w b₁ b₂ n₂ (b₃ :: bs₃)) t) y) i) idx' k' = false
          rw [eval_swap2DetCircuit_tail, decide_eq_false_iff_not]
          rintro ⟨j, hj, _⟩; exact hnomatch y i j hj

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Two bitvectors of the same shape `bs` with `WordOK` root words having the same non-null bit
`0` and identical children satisfy the same `ValidSubtree` predicate. -/
lemma validSubtree_of_eq_children_eq_bit0 {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ThresholdWeighting G} {n : ℕ} {X : HostGraph G Δ n} {H : G.Subgraph}
    {w : ℕ} {ρ : PartialAssign Δ n} {rem : List V} {bs : List ℕ}
    {t₁ t₂ : Fin (treeBits w bs) → Bool}
    (hv₁ : ValidSubtree X H w ρ rem bs t₁)
    (hok₂ : WordOK (treeRootWord t₂))
    (hb0 : treeRootWord t₂ 0 = treeRootWord t₁ 0)
    (hch : match bs with
      | [] => True
      | _ :: _ => ∀ i, treeChild t₂ i = treeChild t₁ i) :
    ValidSubtree X H w ρ rem bs t₂ := by
  cases rem with
  | nil =>
    cases bs with
    | nil =>
      refine ⟨hok₂, ?_⟩
      change treeRootWord t₂ 0 = true ↔ ExtendsTo X H ρ
      rw [hb0]
      exact hv₁.2
    | cons _ _ => exact hv₁.elim
  | cons v rem' =>
    cases bs with
    | nil => exact hv₁.elim
    | cons b bs' =>
      rcases hv₁ with ⟨hok₁, hr₁, hc₁, hu₁, hco₁⟩
      have hok_t₂ : TreeOK w (b :: bs') t₂ := by
        refine ⟨hok₂, fun i => by rw [hch i]; exact hok₁.2.1 i, fun h0 idx => ?_⟩
        have h0₁ : treeRootWord t₁ 0 = false := hb0.symm.trans h0
        have hall₁ := hok₁.2.2 h0₁
        refine Fin.addCases (fun c => hok₂ h0 c) (fun p => ?_) idx
        obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective p
        change treeChild t₂ i k = false
        rw [hch i]; exact hall₁ _
      refine ⟨hok_t₂, by rwa [hb0], ?_, ?_, ?_⟩
      · intro i hi; rw [hch i] at hi ⊢; exact hc₁ i hi
      · intro i₁ i₂ h1 h2 hEq
        rw [hch i₁] at h1 hEq; rw [hch i₂] at h2 hEq
        exact hu₁ i₁ i₂ h1 h2 hEq
      · intro x hx
        obtain ⟨i, hi, hr⟩ := hco₁ x hx
        exact ⟨i, by rw [hch i]; exact hi, by rw [hch i]; exact hr⟩

/-- Exact semantic correctness of `swap2DetCircuit`: given `v₁ ≠ v₂`, `v₁ ∈ H.verts`,
`ρ v₁ = none`, `ρ v₂ = none`, and a `ValidSubtree` for `v₁ :: v₂ :: rem_tail` of shape
`b₁ :: b₂ :: bs_tail`, `swap2DetCircuit` deterministically preserves the root word and outputs a
`ValidSubtree` for `v₂ :: v₁ :: rem_tail` of shape `partSize Δ n v₂ :: b₁ :: bs_tail`. -/
theorem eval_swap2DetCircuit_valid {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ThresholdWeighting G} {n : ℕ} (hn : 1 ≤ n)
    {X : HostGraph G Δ n} {H : G.Subgraph} {ρ : PartialAssign Δ n}
    {v₁ v₂ : V} (hne : v₁ ≠ v₂) (hv1H : v₁ ∈ H.verts)
    (hnone1 : ρ v₁ = none) (hnone2 : ρ v₂ = none)
    {rem_tail : List V} {b₁ b₂ : ℕ} {bs_tail : List ℕ}
    {t : Fin (treeBits (vertWordBits n) (b₁ :: b₂ :: bs_tail)) → Bool}
    (hv : ValidSubtree X H (vertWordBits n) ρ (v₁ :: v₂ :: rem_tail) (b₁ :: b₂ :: bs_tail) t) :
    let out := ac0Eval (swap2DetCircuit (vertWordBits n) b₁ b₂ (partSize Δ n v₂) bs_tail) t
    treeRootWord out = treeRootWord t ∧
    ValidSubtree X H (vertWordBits n) ρ (v₂ :: v₁ :: rem_tail)
      (partSize Δ n v₂ :: b₁ :: bs_tail) out := by
  let w := vertWordBits n
  let n₂ := partSize Δ n v₂
  let out := ac0Eval (swap2DetCircuit w b₁ b₂ n₂ bs_tail) t
  obtain ⟨hroot, hchY, hgrRoot⟩ := eval_swap2DetCircuit_parts w b₁ b₂ n₂ bs_tail t
  rcases hv with ⟨hok, hroot_iff, hch1, huniq1, hcomp1⟩
  have hmatch_iff : ∀ (y : Fin n₂) (i : Fin b₁) (j : Fin b₂),
      treeRootWord (treeChild (treeChild t i) j) = encodeNatWord w y.val →
      treeChild (treeChild t i) j ⟨0, treeBits_pos w bs_tail⟩ = true ∧
      treeChild t i ⟨0, treeBits_pos w (b₂ :: bs_tail)⟩ = true ∧
      ∃ x : Fin (partSize Δ n v₁),
        treeRootWord (treeChild t i) = encodeNatWord w x.val ∧
        ValidSubtree X H w (Function.update (Function.update ρ v₂ (some y)) v₁ (some x))
          rem_tail bs_tail (treeChild (treeChild t i) j) := by
    intro y i j hEq
    have hj0 : treeChild (treeChild t i) j ⟨0, treeBits_pos w bs_tail⟩ = true := by
      rw [← treeRootWord_bit0 (t := treeChild (treeChild t i) j), hEq, encodeNatWord_zero]
    have hi0 : treeChild t i ⟨0, treeBits_pos w (b₂ :: bs_tail)⟩ = true := by
      by_contra hnt
      have hif : treeRootWord (treeChild t i) 0 = false := by
        rw [treeRootWord_bit0]; exact Bool.eq_false_iff.mpr hnt
      have hall := (hok.2.1 i).2.2 hif
      have hjf : treeChild (treeChild t i) j ⟨0, treeBits_pos w bs_tail⟩ = false := hall _
      rw [hjf] at hj0; exact Bool.noConfusion hj0
    obtain ⟨x, hrx, hvx⟩ := hch1 i hi0
    obtain ⟨y', hry', hvy'⟩ := hvx.2.2.1 j hj0
    have hy_eq : y' = y := Fin.ext (encodeNatWord_inj
      (partSize_lt_two_pow_vertWordBits Δ hn v₂ y')
      (partSize_lt_two_pow_vertWordBits Δ hn v₂ y) (hry'.symm.trans hEq))
    subst hy_eq
    have hcomm : Function.update (Function.update ρ v₁ (some x)) v₂ (some y') =
        Function.update (Function.update ρ v₂ (some y')) v₁ (some x) :=
      Function.update_comm hne (some x) (some y') ρ
    rw [hcomm] at hvy'
    exact ⟨hj0, hi0, x, hrx, hvy'⟩
  have hhasY_iff : ∀ y : Fin n₂,
      (∃ (i : Fin b₁) (j : Fin b₂),
        treeRootWord (treeChild (treeChild t i) j) = encodeNatWord w y.val) ↔
      ExtendsTo X H (Function.update ρ v₂ (some y)) := by
    intro y
    constructor
    · rintro ⟨i, j, hEq⟩
      obtain ⟨hj0, _, x, _, hvy⟩ := hmatch_iff y i j hEq
      have hext := (validSubtree_root_iff hvy).mp hj0
      exact extendsTo_of_update (by rw [Function.update_of_ne hne]; exact hnone1) hext
    · rintro ⟨φ, hφ, hagree⟩
      let x := φ ⟨v₁, mem_subgraphVertsFinset.mpr hv1H⟩
      have hext2 : ExtendsTo X H (Function.update (Function.update ρ v₁ (some x)) v₂ (some y)) := by
        refine ⟨φ, hφ, fun z hz val hrz => ?_⟩
        by_cases hzv2 : z = v₂
        · subst hzv2; simp only [Function.update_self, Option.some.injEq] at hrz; subst hrz
          exact hagree z hz y (by simp)
        · rw [Function.update_of_ne hzv2] at hrz
          by_cases hzv1 : z = v₁
          · subst hzv1; simp only [Function.update_self, Option.some.injEq] at hrz; subst hrz; rfl
          · rw [Function.update_of_ne hzv1] at hrz
            exact hagree z hz val (by rw [Function.update_of_ne hzv2]; exact hrz)
      have hext1 : ExtendsTo X H (Function.update ρ v₁ (some x)) :=
        extendsTo_of_update (by rw [Function.update_of_ne hne.symm]; exact hnone2) hext2
      obtain ⟨i, hi0, hrx⟩ := hcomp1 x hext1
      obtain ⟨x', hrx', hvx'⟩ := hch1 i hi0
      have hxeq : x' = x := Fin.ext (encodeNatWord_inj
        (partSize_lt_two_pow_vertWordBits Δ hn v₁ x')
        (partSize_lt_two_pow_vertWordBits Δ hn v₁ x) (hrx'.symm.trans hrx))
      subst hxeq
      obtain ⟨j, _, hry⟩ := hvx'.2.2.2.2 y hext2
      exact ⟨i, j, hry⟩
  have hgrand_of_match : ∀ (y : Fin n₂) (i : Fin b₁) (j₀ : Fin b₂),
      treeRootWord (treeChild (treeChild t i) j₀) = encodeNatWord w y.val →
      ∃ x : Fin (partSize Δ n v₁),
        treeRootWord (treeChild (treeChild out y) i) = encodeNatWord w x.val ∧
        ValidSubtree X H w (Function.update (Function.update ρ v₂ (some y)) v₁ (some x))
          rem_tail bs_tail (treeChild (treeChild out y) i) := by
    intro y i j₀ hEq₀
    obtain ⟨hj0, hi0, x, hrx, hvy₀⟩ := hmatch_iff y i j₀ hEq₀
    have huniq_j : ∀ j : Fin b₂,
        treeRootWord (treeChild (treeChild t i) j) = encodeNatWord w y.val → j = j₀ := by
      intro j hEq
      obtain ⟨hj', _, _, _, _⟩ := hmatch_iff y i j hEq
      obtain ⟨_, _, hvx⟩ := hch1 i hi0
      exact hvx.2.2.2.1 j j₀ hj' hj0 (hEq.trans hEq₀.symm)
    have hgr_root : treeRootWord (treeChild (treeChild out y) i) = encodeNatWord w x.val := by
      funext c
      rw [hgrRoot y i c, decide_eq_true ⟨j₀, hEq₀⟩, Bool.true_and, hrx]
    refine ⟨x, hgr_root, validSubtree_of_eq_children_eq_bit0 hvy₀ ?_ ?_ ?_⟩
    · rw [hgr_root]; intro h0; rw [encodeNatWord_zero] at h0; exact Bool.noConfusion h0
    · rw [hgr_root, encodeNatWord_zero, treeRootWord_bit0, hj0]
    · cases bs_tail with
      | nil => trivial
      | cons b₃ bs₃ =>
        intro idx
        funext k
        rw [eval_swap2DetCircuit_tail, Bool.eq_iff_iff, decide_eq_true_iff]
        constructor
        · rintro ⟨j, hj, hbit⟩; rwa [huniq_j j hj] at hbit
        · intro hbit; exact ⟨j₀, hEq₀, hbit⟩
  have hgrand_false : ∀ (y : Fin n₂) (i : Fin b₁),
      (¬ ∃ j : Fin b₂, treeRootWord (treeChild (treeChild t i) j) = encodeNatWord w y.val) →
      ∀ k, treeChild (treeChild out y) i k = false := by
    intro y i hno k
    cases bs_tail with
    | nil =>
      change treeRootWord (treeChild (treeChild out y) i) k = false
      rw [hgrRoot y i k, decide_eq_false hno]; rfl
    | cons b₃ bs₃ =>
      refine Fin.addCases (fun c => ?_) (fun p => ?_) k
      · change treeRootWord (treeChild (treeChild out y) i) c = false
        rw [hgrRoot y i c, decide_eq_false hno]; rfl
      · obtain ⟨⟨idx, m⟩, rfl⟩ := finProdFinEquiv.surjective p
        change treeChild (treeChild (treeChild out y) i) idx m = false
        rw [eval_swap2DetCircuit_tail, decide_eq_false_iff_not]
        rintro ⟨j, hj, _⟩; exact hno ⟨j, hj⟩
  have hok_childY : ∀ y : Fin n₂, TreeOK w (b₁ :: bs_tail) (treeChild out y) := by
    intro y
    refine ⟨fun h0 c => ?_, fun i => ?_, fun h0 idx => ?_⟩
    · have h0' := hchY y 0; simp only [encodeNatWord_zero, Bool.and_true] at h0'
      rw [hchY y c, ← h0', h0]; rfl
    · by_cases hex : ∃ j : Fin b₂,
          treeRootWord (treeChild (treeChild t i) j) = encodeNatWord w y.val
      · obtain ⟨j₀, hj₀⟩ := hex
        obtain ⟨_, _, hvg⟩ := hgrand_of_match y i j₀ hj₀
        exact validSubtree_treeOK hvg
      · exact allFalse_treeOK w bs_tail (treeChild (treeChild out y) i) (hgrand_false y i hex)
    · have h0' := hchY y 0; simp only [encodeNatWord_zero, Bool.and_true] at h0'
      have hno : ¬ ∃ i j, treeRootWord (treeChild (treeChild t i) j) = encodeNatWord w y.val :=
        decide_eq_false_iff_not.mp (h0'.symm.trans h0)
      refine Fin.addCases (fun c => ?_) (fun p => ?_) idx
      · change treeRootWord (treeChild out y) c = false
        rw [hchY y c, decide_eq_false hno]; rfl
      · obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective p
        exact hgrand_false y i (fun ⟨j, hj⟩ => hno ⟨i, j, hj⟩) k
  have hok_out : TreeOK w (n₂ :: b₁ :: bs_tail) out := by
    refine ⟨hroot ▸ hok.1, hok_childY, fun h0 idx => ?_⟩
    have h0t : treeRootWord t 0 = false := hroot ▸ h0
    have hallt := hok.2.2 h0t
    exact eval_swap2DetCircuit_allFalse w b₁ b₂ n₂ bs_tail t hallt idx
  refine ⟨hroot, hok_out, by rwa [hroot], ?_, ?_, ?_⟩
  · intro y hy
    have hy' : decide (∃ i j, treeRootWord (treeChild (treeChild t i) j) =
        encodeNatWord w y.val) = true := by
      have h0 := hchY y 0; simp only [encodeNatWord_zero, Bool.and_true] at h0
      rw [← treeRootWord_bit0 (t := treeChild out y)] at hy; exact h0.symm.trans hy
    refine ⟨y, funext fun c => by rw [hchY y c, hy', Bool.true_and],
      hok_childY y, ?_, ?_, ?_, ?_⟩
    · rw [hchY y 0, encodeNatWord_zero, Bool.and_true, decide_eq_true_iff, hhasY_iff y]
    · intro i hi
      have hex : ∃ j : Fin b₂,
          treeRootWord (treeChild (treeChild t i) j) = encodeNatWord w y.val := by
        by_contra hno
        have hf := hgrand_false y i hno ⟨0, treeBits_pos w bs_tail⟩
        rw [hf] at hi; exact Bool.noConfusion hi
      obtain ⟨j₀, hj₀⟩ := hex
      exact hgrand_of_match y i j₀ hj₀
    · intro i₁ i₂ h1 h2 hEq
      have hex1 : ∃ j, treeRootWord (treeChild (treeChild t i₁) j) = encodeNatWord w y.val := by
        by_contra hno; have hf := hgrand_false y i₁ hno ⟨0, treeBits_pos w bs_tail⟩
        rw [hf] at h1; exact Bool.noConfusion h1
      have hex2 : ∃ j, treeRootWord (treeChild (treeChild t i₂) j) = encodeNatWord w y.val := by
        by_contra hno; have hf := hgrand_false y i₂ hno ⟨0, treeBits_pos w bs_tail⟩
        rw [hf] at h2; exact Bool.noConfusion h2
      obtain ⟨j₁, hj₁⟩ := hex1
      obtain ⟨j₂, hj₂⟩ := hex2
      obtain ⟨_, hi1_0, x₁, hrx₁, _⟩ := hmatch_iff y i₁ j₁ hj₁
      obtain ⟨_, hi2_0, x₂, hrx₂, _⟩ := hmatch_iff y i₂ j₂ hj₂
      have hr1 : treeRootWord (treeChild (treeChild out y) i₁) = treeRootWord (treeChild t i₁) := by
        funext c; rw [hgrRoot y i₁ c, decide_eq_true ⟨j₁, hj₁⟩, Bool.true_and]
      have hr2 : treeRootWord (treeChild (treeChild out y) i₂) = treeRootWord (treeChild t i₂) := by
        funext c; rw [hgrRoot y i₂ c, decide_eq_true ⟨j₂, hj₂⟩, Bool.true_and]
      rw [hr1, hr2] at hEq
      exact huniq1 i₁ i₂ hi1_0 hi2_0 hEq
    · intro x hext
      have hcomm : Function.update (Function.update ρ v₂ (some y)) v₁ (some x) =
          Function.update (Function.update ρ v₁ (some x)) v₂ (some y) :=
        Function.update_comm hne.symm (some y) (some x) ρ
      rw [hcomm] at hext
      have hext1 : ExtendsTo X H (Function.update ρ v₁ (some x)) :=
        extendsTo_of_update (by rw [Function.update_of_ne hne.symm]; exact hnone2) hext
      obtain ⟨i, hi0, hrx⟩ := hcomp1 x hext1
      obtain ⟨x', hrx', hvx'⟩ := hch1 i hi0
      have hxeq : x' = x := Fin.ext (encodeNatWord_inj
        (partSize_lt_two_pow_vertWordBits Δ hn v₁ x')
        (partSize_lt_two_pow_vertWordBits Δ hn v₁ x) (hrx'.symm.trans hrx))
      subst hxeq
      obtain ⟨j₀, _, hry⟩ := hvx'.2.2.2.2 y hext
      have hr_out : treeRootWord (treeChild (treeChild out y) i) = encodeNatWord w x'.val := by
        funext c; rw [hgrRoot y i c, decide_eq_true ⟨j₀, hry⟩, Bool.true_and, hrx']
      exact ⟨i, by rw [← treeRootWord_bit0 (t := treeChild (treeChild out y) i),
        hr_out, encodeNatWord_zero], hr_out⟩
  · intro y₁ y₂ h1 h2 hEq
    have h1' : decide (∃ i j, treeRootWord (treeChild (treeChild t i) j) =
        encodeNatWord w y₁.val) = true := by
      have h0 := hchY y₁ 0; simp only [encodeNatWord_zero, Bool.and_true] at h0
      rw [← treeRootWord_bit0 (t := treeChild out y₁)] at h1; exact h0.symm.trans h1
    have h2' : decide (∃ i j, treeRootWord (treeChild (treeChild t i) j) =
        encodeNatWord w y₂.val) = true := by
      have h0 := hchY y₂ 0; simp only [encodeNatWord_zero, Bool.and_true] at h0
      rw [← treeRootWord_bit0 (t := treeChild out y₂)] at h2; exact h0.symm.trans h2
    have henc : encodeNatWord w y₁.val = encodeNatWord w y₂.val := by
      funext c
      have hc := congrFun hEq c
      change treeRootWord (treeChild out y₁) c = treeRootWord (treeChild out y₂) c at hc
      rw [hchY y₁ c, hchY y₂ c, h1', h2', Bool.true_and, Bool.true_and] at hc
      exact hc
    exact Fin.ext (encodeNatWord_inj
      (partSize_lt_two_pow_vertWordBits Δ hn v₂ y₁)
      (partSize_lt_two_pow_vertWordBits Δ hn v₂ y₂) henc)
  · intro y hy
    have hy' : decide (∃ i j, treeRootWord (treeChild (treeChild t i) j) =
        encodeNatWord w y.val) = true := decide_eq_true ((hhasY_iff y).mpr hy)
    exact ⟨y, by rw [← treeRootWord_bit0 (t := treeChild out y),
        hchY y 0, hy', encodeNatWord_zero]; rfl,
      funext fun c => by rw [hchY y c, hy', Bool.true_and]⟩

end Swap2Det

end

end Papers.lipics_ipec_2019_24

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Elsholtz, Clemens Heuberger,
   Daniel Krenn, "Algorithmic counting of nonequivalent compact Huffman codes", arXiv:1901.11343
   (v4), https://arxiv.org/abs/1901.11343, DOI: https://doi.org/10.1007/s00200-022-00593-0.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Mathlib.RingTheory.PowerSeries.Inverse
public import PaperLib.InformationTheory.Coding.CompactPrefixFree

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Algorithmic Counting of Nonequivalent Compact Huffman Codes

This module defines the combinatorial objects, integer sequences, formal power series, and
operational trace records studied in Christian Elsholtz, Clemens Heuberger, and Daniel Krenn,
*"Algorithmic counting of nonequivalent compact Huffman codes"*, `arXiv:1901.11343v4`, under
standard Lean axioms.

## Main definitions

* `Papers.«arxiv-1901.11343».UnitFractionPartitionSet`, `fSeq`, `gSeq`: the set of nondecreasing
  `t`-adic unit fraction partitions `1 = ∑_{i=1}^r t^{-x_i}` (`\eqref{eq:f_t}`,
  `unit-fractions-calc-time.tex:175`), its cardinality `f_t(r)`, and the reparametrized sequence
  `g_t(n) = f_t(1 + n(t - 1))` (`unit-fractions-calc-time.tex:211`).
* `Papers.«arxiv-1901.11343».CompactHuffmanCode`, `NonequivCompactHuffmanCode`: compact prefix-free
  codes of cardinality `r` over an alphabet `α`, and their quotient modulo codeword-length multiset
  equivalence (`unit-fractions-calc-time.tex:115, 187-196`).
* `Papers.«arxiv-1901.11343».CompleteTAryTree`, `NonequivCompleteTAryTree`: complete rooted `t`-ary
  trees with `r` leaves modulo level-number equivalence (`unit-fractions-calc-time.tex:117, 180`).
* `Papers.«arxiv-1901.11343».IsProperWord`, `ProperWordSet`: proper words in the sense of Even and
  Lempel (`unit-fractions-calc-time.tex:119, 183`).
* `Papers.«arxiv-1901.11343».IsBoundedDegreeSeq`, `BoundedDegreeSeqSet`: bounded degree sequences
  in the sense of Komlós, Moser, and Nemetz (`unit-fractions-calc-time.tex:120, 184`).
* `Papers.«arxiv-1901.11343».hp`, `sigma`: geometric exponent sums `[j]_t = 1 + t + … + t^{j-1}`
  (`\eqref{eq:hp}`, `unit-fractions-calc-time.tex:558`) and `σ_j = ∑_{i=1}^j [i]_t`
  (`unit-fractions-calc-time.tex:595`).
* `Papers.«arxiv-1901.11343».huffmanGenSeries`, `huffmanNumSeries`, `huffmanDenSeries`,
  `geomProdSeries`: the generating function `H_t(q) = ∑_{n≥0} g_t(n) q^n`, its alternating
  numerator and denominator series (`\eqref{eq:power-series}`, `unit-fractions-calc-time.tex:550`),
  and the geometric-series product `∏_{i=1}^j 1 / (1 - q^{[i]_t})` (`\eqref{eq:product-geometric}`,
  `unit-fractions-calc-time.tex:620`).
* `Papers.«arxiv-1901.11343».TruncSeries`, `AlgTrace`, `AlgRunResult`: precision-`N` integer series
  and high-level operation/memory trace records (`\eqref{eq:cost-ps-operations}`).
-/

public section

namespace Papers.arxiv_1901_11343

open PaperLib

/-! ### 1. Unit fraction partitions and sequences `f_t(r)`, `g_t(n)` -/

/-- The set of integer tuples `(x₁, …, x_r) ∈ ℤ^r` satisfying `0 ≤ x₁ ≤ … ≤ x_r` and
`∑_{i=1}^r 1 / t^{x_i} = 1` (`\eqref{eq:f_t}`, `unit-fractions-calc-time.tex:175`). -/
@[expose] def UnitFractionPartitionSet (t r : ℕ) : Set (Fin r → ℤ) :=
  { x : Fin r → ℤ |
    (∀ i : Fin r, 0 ≤ x i) ∧
      Monotone x ∧
      (∑ i : Fin r, (1 : ℚ) / (t : ℚ) ^ (x i)) = 1 }

/-- `f_t(r)` (`\eqref{eq:f_t}`, `unit-fractions-calc-time.tex:175`): the number of partitions of
`1` into `r` nonpositive powers of `t` with `0 ≤ x₁ ≤ … ≤ x_r`. -/
noncomputable def fSeq (t r : ℕ) : ℕ :=
  (UnitFractionPartitionSet t r).ncard

/-- `g_t(n) = f_t(1 + n(t - 1))` (`unit-fractions-calc-time.tex:211`): the reduced counting sequence
at valid leaf counts `r = 1 + n(t - 1)`. -/
noncomputable def gSeq (t n : ℕ) : ℕ :=
  fSeq t (1 + n * (t - 1))

/-- Cardinality of `UnitFractionPartitionSet t r` equals `fSeq t r`. -/
theorem ncard_unitFractionPartitionSet (t r : ℕ) :
    (UnitFractionPartitionSet t r).ncard = fSeq t r := by
  unfold fSeq; rfl

/-- Evaluation of `fSeq` along the arithmetic progression `1 + n * (t - 1)` equals `gSeq t n`. -/
theorem fSeq_one_add_mul_sub_one (t n : ℕ) :
    fSeq t (1 + n * (t - 1)) = gSeq t n := by
  unfold gSeq; rfl

/-! ### 2. The four equivalent combinatorial families -/

/-- A compact Huffman code of size `r` over alphabet `α` (`unit-fractions-calc-time.tex:187-196`):
a finite set of `r` codewords over `α` that is prefix-free and maximal with respect to
prefix-freeness (`PaperLib.InformationTheory.IsCompactPrefixFree`). -/
@[ext]
structure CompactHuffmanCode (α : Type*) (r : ℕ) where
  /-- Underlying finite set of codewords. -/
  codewords : Finset (List α)
  /-- The code has exactly `r` codewords. -/
  card_eq : codewords.card = r
  /-- The set of codewords is prefix-free and no further word can be added. -/
  isCompact : PaperLib.InformationTheory.IsCompactPrefixFree (codewords : Set (List α))

/-- Multiset of codeword lengths of a compact Huffman code
(`unit-fractions-calc-time.tex:192-194`). -/
@[expose] def CompactHuffmanCode.lengthMultiset {α : Type*} {r : ℕ}
    (C : CompactHuffmanCode α r) : Multiset ℕ :=
  C.codewords.val.map List.length

/-- Every compact Huffman code of size `r` has length multiset of cardinality `r`. -/
@[simp]
theorem CompactHuffmanCode.card_lengthMultiset {α : Type*} {r : ℕ}
    (C : CompactHuffmanCode α r) : C.lengthMultiset.card = r := by
  simp only [CompactHuffmanCode.lengthMultiset, Multiset.card_map, Finset.card_val, C.card_eq]

/-- Mapping a function over `C.lengthMultiset` composes with `List.length` on `C.codewords.val`. -/
theorem CompactHuffmanCode.map_lengthMultiset {α β : Type*} {r : ℕ}
    (C : CompactHuffmanCode α r) (f : ℕ → β) :
    C.lengthMultiset.map f = C.codewords.val.map (fun c ↦ f c.length) := by
  simp only [CompactHuffmanCode.lengthMultiset, Multiset.map_map, Function.comp_def]

/-- Length multiset of an explicitly constructed `CompactHuffmanCode`. -/
@[simp]
theorem CompactHuffmanCode.lengthMultiset_mk {α : Type*} {r : ℕ}
    (cw : Finset (List α)) (hcard : cw.card = r)
    (hcomp : PaperLib.InformationTheory.IsCompactPrefixFree (cw : Set (List α))) :
    (CompactHuffmanCode.mk cw hcard hcomp).lengthMultiset = cw.val.map List.length :=
  rfl

/-- Length-multiset equivalence relation on compact Huffman codes of size `r` over `α`
(`unit-fractions-calc-time.tex:192-196`). -/
@[expose] def CompactHuffmanCode.setoid (α : Type*) (r : ℕ) : Setoid (CompactHuffmanCode α r) where
  r C₁ C₂ := C₁.lengthMultiset = C₂.lengthMultiset
  iseqv := {
    refl := fun _ ↦ rfl
    symm := fun h ↦ h.symm
    trans := fun h₁ h₂ ↦ h₁.trans h₂
  }

/-- Nonequivalent compact Huffman codes of length `r` over alphabet `α`
(`unit-fractions-calc-time.tex:115-116, 186-198`). -/
abbrev NonequivCompactHuffmanCode (α : Type*) (r : ℕ) : Type _ :=
  Quotient (CompactHuffmanCode.setoid α r)

/-- Complete rooted `t`-ary trees (`unit-fractions-calc-time.tex:117-118, 180-182`): every internal
node has `t` ordered children. -/
inductive CompleteTAryTree (t : ℕ) : Type
  | leaf : CompleteTAryTree t
  | node (children : Fin t → CompleteTAryTree t) : CompleteTAryTree t

/-- Total number of leaves in a complete rooted `t`-ary tree. -/
@[expose] def CompleteTAryTree.leafCount {t : ℕ} : CompleteTAryTree t → ℕ
  | .leaf => 1
  | .node children => ∑ i : Fin t, (children i).leafCount

/-- Leaf count of a single leaf is `1`. -/
@[simp]
theorem CompleteTAryTree.leafCount_leaf {t : ℕ} :
    (CompleteTAryTree.leaf : CompleteTAryTree t).leafCount = 1 :=
  rfl

/-- Leaf count of an internal node is the sum of leaf counts of its `t` children. -/
@[simp]
theorem CompleteTAryTree.leafCount_node {t : ℕ} (children : Fin t → CompleteTAryTree t) :
    (CompleteTAryTree.node children).leafCount = ∑ i : Fin t, (children i).leafCount :=
  rfl

/-- Number of leaves at depth `d` in a complete rooted `t`-ary tree (Flajolet–Prodinger 1987 level
number sequence). -/
@[expose] def CompleteTAryTree.leavesAtLevel {t : ℕ} : CompleteTAryTree t → ℕ → ℕ
  | .leaf, 0 => 1
  | .leaf, _ + 1 => 0
  | .node _, 0 => 0
  | .node children, d + 1 => ∑ i : Fin t, (children i).leavesAtLevel d

/-- A single leaf has `1` leaf at depth `0`. -/
@[simp]
theorem CompleteTAryTree.leavesAtLevel_leaf_zero {t : ℕ} :
    (CompleteTAryTree.leaf : CompleteTAryTree t).leavesAtLevel 0 = 1 :=
  rfl

/-- A single leaf has `0` leaves at depth `d + 1`. -/
@[simp]
theorem CompleteTAryTree.leavesAtLevel_leaf_succ {t : ℕ} (d : ℕ) :
    (CompleteTAryTree.leaf : CompleteTAryTree t).leavesAtLevel (d + 1) = 0 :=
  rfl

/-- An internal node has `0` leaves at depth `0`. -/
@[simp]
theorem CompleteTAryTree.leavesAtLevel_node_zero {t : ℕ}
    (children : Fin t → CompleteTAryTree t) :
    (CompleteTAryTree.node children).leavesAtLevel 0 = 0 :=
  rfl

/-- Leaves at depth `d + 1` of an internal node equal the sum of leaves at depth `d` across its
children. -/
@[simp]
theorem CompleteTAryTree.leavesAtLevel_node_succ {t : ℕ}
    (children : Fin t → CompleteTAryTree t) (d : ℕ) :
    (CompleteTAryTree.node children).leavesAtLevel (d + 1) =
      ∑ i : Fin t, (children i).leavesAtLevel d :=
  rfl

/-- A complete rooted `t`-ary tree with exactly `r` leaves. -/
@[ext]
structure SizedCompleteTAryTree (t r : ℕ) where
  /-- Underlying complete rooted `t`-ary tree. -/
  tree : CompleteTAryTree t
  /-- Total leaf count equals `r`. -/
  leafCount_eq : tree.leafCount = r

/-- Level-number equivalence on complete rooted `t`-ary trees with `r` leaves (trees whose canonical
level-greedy representatives coincide; `unit-fractions-calc-time.tex:117-118, 180-182`). -/
@[expose] def SizedCompleteTAryTree.setoid (t r : ℕ) : Setoid (SizedCompleteTAryTree t r) where
  r T₁ T₂ := T₁.tree.leavesAtLevel = T₂.tree.leavesAtLevel
  iseqv := {
    refl := fun _ ↦ rfl
    symm := fun h ↦ h.symm
    trans := fun h₁ h₂ ↦ h₁.trans h₂
  }

/-- Nonequivalent complete rooted `t`-ary trees (level-greedy trees) with `r` leaves
(`unit-fractions-calc-time.tex:117-118, 180-182`). -/
abbrev NonequivCompleteTAryTree (t r : ℕ) : Type :=
  Quotient (SizedCompleteTAryTree.setoid t r)

/-- Available node budget left at the end of a level-count word `w = [a₀, a₁, …, a_m]` starting from
`u` available nodes at the current depth, returning `some u_final` if `a_k ≤ u_k` at every step
(with `u_{k+1} = t * (u_k - a_k)`) and `none` otherwise. -/
@[expose] def properWordRemainder (t : ℕ) : ℕ → List ℕ → Option ℕ
  | u, [] => some u
  | u, a :: rest =>
    if a ≤ u then properWordRemainder t (t * (u - a)) rest else none

/-- Base case of `properWordRemainder` on the empty word. -/
@[simp]
theorem properWordRemainder_nil (t u : ℕ) :
    properWordRemainder t u [] = some u :=
  rfl

/-- Step equation of `properWordRemainder` on `a :: rest`. -/
@[simp]
theorem properWordRemainder_cons (t u a : ℕ) (rest : List ℕ) :
    properWordRemainder t u (a :: rest) =
      if a ≤ u then properWordRemainder t (t * (u - a)) rest else none :=
  rfl

/-- A word `w = [a₀, a₁, …, a_m] : List ℕ` is a *proper word* of leaf-sum `r` in the sense of Even
and Lempel (1972) (`unit-fractions-calc-time.tex:119, 183-184`) if it is nonempty with positive last
entry (no trailing zero levels), total leaf count `w.sum = r`, and exact characteristic-sum
exhaustion `properWordRemainder t 1 w = some 0`. -/
@[expose] def IsProperWord (t r : ℕ) (w : List ℕ) : Prop :=
  ∃ hne : w ≠ [],
    0 < w.getLast hne ∧
      w.sum = r ∧
      properWordRemainder t 1 w = some 0

/-- Set of proper words (Even–Lempel 1972) for radix `t` and length `r`. -/
@[expose] def ProperWordSet (t r : ℕ) : Set (List ℕ) :=
  { w : List ℕ | IsProperWord t r w }

/-- Chain condition `1 ≤ b₀ ≤ 1` and `1 ≤ b_k ≤ t * b_{k-1}` on internal-node degree sequences. -/
@[expose] def IsBoundedDegreeChain (t : ℕ) : List ℕ → Prop
  | [] => True
  | b₀ :: rest =>
    b₀ = 1 ∧ (∀ b ∈ rest, 1 ≤ b) ∧ List.IsChain (fun x y ↦ y ≤ t * x) (b₀ :: rest)

/-- The empty list satisfies `IsBoundedDegreeChain`. -/
@[simp]
theorem isBoundedDegreeChain_nil (t : ℕ) :
    IsBoundedDegreeChain t [] :=
  trivial

/-- Characterization of `IsBoundedDegreeChain` on a nonempty list `b₀ :: rest`. -/
theorem isBoundedDegreeChain_cons_iff (t b₀ : ℕ) (rest : List ℕ) :
    IsBoundedDegreeChain t (b₀ :: rest) ↔
      b₀ = 1 ∧ (∀ b ∈ rest, 1 ≤ b) ∧ List.IsChain (fun x y ↦ y ≤ t * x) (b₀ :: rest) :=
  Iff.rfl

/-- A sequence `b : List ℕ` is a *bounded degree sequence* for `(t, r)` in the sense of Komlós,
Moser, and Nemetz (1984) (`unit-fractions-calc-time.tex:120-121, 184-185`) if `b` satisfies
`IsBoundedDegreeChain t b` and `1 + (t - 1) * b.sum = r`. -/
@[expose] def IsBoundedDegreeSeq (t r : ℕ) (b : List ℕ) : Prop :=
  IsBoundedDegreeChain t b ∧ 1 + b.sum * (t - 1) = r

/-- Set of bounded degree sequences (Komlós–Moser–Nemetz 1984) for radix `t` and leaf count `r`. -/
@[expose] def BoundedDegreeSeqSet (t r : ℕ) : Set (List ℕ) :=
  { b : List ℕ | IsBoundedDegreeSeq t r b }

/-- Membership in `BoundedDegreeSeqSet t r`. -/
theorem mem_boundedDegreeSeqSet_iff {t r : ℕ} {b : List ℕ} :
    b ∈ BoundedDegreeSeqSet t r ↔ IsBoundedDegreeChain t b ∧ 1 + b.sum * (t - 1) = r :=
  Iff.rfl

/-- Set of bounded degree sequences indexed directly by internal-node sum `n`
(`b.sum = n`, corresponding to `r = 1 + n(t - 1)`). -/
@[expose] def InternalDegreeSeqSet (t n : ℕ) : Set (List ℕ) :=
  { b : List ℕ | IsBoundedDegreeChain t b ∧ b.sum = n }

/-- Membership in `InternalDegreeSeqSet t n`. -/
theorem mem_internalDegreeSeqSet_iff {t n : ℕ} {b : List ℕ} :
    b ∈ InternalDegreeSeqSet t n ↔ IsBoundedDegreeChain t b ∧ b.sum = n :=
  Iff.rfl

/-! ### 3. Geometric exponents `[j]_t`, `σ_j` and formal power series (`Section 3` & `Section 4`) -/

/-- Geometric sum `[j]_t := 1 + t + … + t^{j-1}` (`\eqref{eq:hp}`,
`unit-fractions-calc-time.tex:558`), with `[0]_t = 0`. -/
def hp (t j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range j, t ^ i

/-- Cumulative minimum-exponent sum `σ_j := ∑_{i=1}^j [i]_t`
(`unit-fractions-calc-time.tex:595`). -/
def sigma (t j : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 j, hp t i

/-- `[0]_t = 0`. -/
@[simp]
theorem hp_zero (t : ℕ) : hp t 0 = 0 := by
  simp only [hp, Finset.range_zero, Finset.sum_empty]

/-- `[1]_t = 1`. -/
@[simp]
theorem hp_one (t : ℕ) : hp t 1 = 1 := by
  simp only [hp, Finset.range_one, Finset.sum_singleton, pow_zero]

/-- Recurrence `[j + 1]_t = 1 + t * [j]_t` used in Algorithm 1 (`pseudocode.tex:7`). -/
theorem hp_succ (t j : ℕ) : hp t (j + 1) = 1 + t * hp t j := by
  unfold hp
  rw [Finset.sum_range_succ', pow_zero, add_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pow_succ']

/-- For `1 ≤ t` and `1 ≤ j`, `[j]_t ≥ t ^ (j - 1) ≥ 1`. -/
theorem pow_pred_le_hp {t j : ℕ} (hj : 1 ≤ j) : t ^ (j - 1) ≤ hp t j := by
  unfold hp
  have hmem : j - 1 ∈ Finset.range j := Finset.mem_range.mpr (by omega)
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem

/-- For `1 ≤ t` and `1 ≤ j`, `1 ≤ [j]_t`. -/
theorem hp_pos {t j : ℕ} (ht : 1 ≤ t) (hj : 1 ≤ j) : 1 ≤ hp t j :=
  le_trans (Nat.one_le_pow (j - 1) t ht) (pow_pred_le_hp hj)

/-- `σ_0 = 0`. -/
@[simp]
theorem sigma_zero (t : ℕ) : sigma t 0 = 0 := by
  simp only [sigma, Finset.Icc_eq_empty (by decide : ¬ 1 ≤ 0), Finset.sum_empty]

/-- Recurrence `σ_{j + 1} = σ_j + [j + 1]_t` used in Algorithm 1 (`pseudocode.tex:7`). -/
theorem sigma_succ (t j : ℕ) : sigma t (j + 1) = sigma t j + hp t (j + 1) := by
  unfold sigma
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ j + 1)]

/-- `j ≤ σ_j` for `1 ≤ t`. -/
theorem le_sigma {t : ℕ} (ht : 1 ≤ t) (j : ℕ) : j ≤ sigma t j := by
  induction j with
  | zero => simp only [sigma_zero, le_refl]
  | succ j ih =>
    rw [sigma_succ]
    have : 1 ≤ hp t (j + 1) := hp_pos ht (by omega)
    omega

/-- The geometric series `1 / (1 - q^m) = ∑_{k≥0} q^{k m}` in `ℤ⟦X⟧` (for `1 ≤ m`), whose `n`-th
coefficient is `1` if `m ∣ n` and `0` otherwise. -/
noncomputable def geomSeries (m : ℕ) : _root_.PowerSeries ℤ :=
  _root_.PowerSeries.mk fun n ↦ if m ∣ n then 1 else 0

/-- Coefficient formula for `geomSeries m`. -/
@[simp]
theorem coeff_geomSeries (m n : ℕ) :
    _root_.PowerSeries.coeff n (geomSeries m) = if m ∣ n then 1 else 0 := by
  simp only [geomSeries, _root_.PowerSeries.coeff_mk]

/-- The shifted geometric series `q^m / (1 - q^m) = ∑_{k≥1} q^{k m}` in `ℤ⟦X⟧` (for `1 ≤ m`), whose
`n`-th coefficient is `1` if `1 ≤ n ∧ m ∣ n` and `0` otherwise. -/
noncomputable def shiftedGeomSeries (m : ℕ) : _root_.PowerSeries ℤ :=
  _root_.PowerSeries.mk fun n ↦ if 1 ≤ n ∧ m ∣ n then 1 else 0

/-- Coefficient formula for `shiftedGeomSeries m`. -/
@[simp]
theorem coeff_shiftedGeomSeries (m n : ℕ) :
    _root_.PowerSeries.coeff n (shiftedGeomSeries m) = if 1 ≤ n ∧ m ∣ n then 1 else 0 := by
  simp only [shiftedGeomSeries, _root_.PowerSeries.coeff_mk]

/-- Finite product `∏_{i=1}^j 1 / (1 - q^{[i]_t})` in `ℤ⟦X⟧` (`\eqref{eq:product-geometric}`,
`unit-fractions-calc-time.tex:620`). -/
noncomputable def geomProdSeries (t j : ℕ) : _root_.PowerSeries ℤ :=
  ∏ i ∈ Finset.Icc 1 j, geomSeries (hp t i)

/-- `geomProdSeries t 0 = 1`. -/
@[simp]
theorem geomProdSeries_zero (t : ℕ) : geomProdSeries t 0 = 1 := by
  simp only [geomProdSeries, Finset.Icc_eq_empty (by decide : ¬ 1 ≤ 0), Finset.prod_empty]

/-- Step factorization `geomProdSeries t (j + 1) = geomProdSeries t j * geomSeries (hp t (j + 1))`.
-/
theorem geomProdSeries_succ (t j : ℕ) :
    geomProdSeries t (j + 1) = geomProdSeries t j * geomSeries (hp t (j + 1)) := by
  unfold geomProdSeries
  rw [Finset.prod_Icc_succ_top (Nat.succ_pos j)]

/-- The constant term of `geomProdSeries t j` is `1`. -/
@[simp]
theorem constantCoeff_geomProdSeries (t j : ℕ) :
    _root_.PowerSeries.constantCoeff (geomProdSeries t j) = 1 := by
  unfold geomProdSeries
  rw [map_prod]
  apply Finset.prod_eq_one
  intro i _
  rw [← _root_.PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_geomSeries,
    ite_eq_left (dvd_zero _)]

/-- Finite product `∏_{i=1}^j q^{[i]_t} / (1 - q^{[i]_t})` in `ℤ⟦X⟧` appearing as the `j`-th term
factor of numerator and denominator in `\eqref{eq:power-series}`
(`unit-fractions-calc-time.tex:551-554`). -/
noncomputable def shiftedGeomProdSeries (t j : ℕ) : _root_.PowerSeries ℤ :=
  ∏ i ∈ Finset.Icc 1 j, shiftedGeomSeries (hp t i)

/-- `shiftedGeomProdSeries t 0 = 1`. -/
@[simp]
theorem shiftedGeomProdSeries_zero (t : ℕ) : shiftedGeomProdSeries t 0 = 1 := by
  simp only [shiftedGeomProdSeries, Finset.Icc_eq_empty (by decide : ¬ 1 ≤ 0), Finset.prod_empty]

/-- Step factorization of `shiftedGeomProdSeries`. -/
theorem shiftedGeomProdSeries_succ (t j : ℕ) :
    shiftedGeomProdSeries t (j + 1) =
      shiftedGeomProdSeries t j * shiftedGeomSeries (hp t (j + 1)) := by
  unfold shiftedGeomProdSeries
  rw [Finset.prod_Icc_succ_top (Nat.succ_pos j)]

/-- Generating function `H_t(q) = ∑_{n=0}^∞ g_t(n) q^n` in `ℤ⟦X⟧` (`\eqref{eq:power-series}`,
`unit-fractions-calc-time.tex:550`). -/
noncomputable def huffmanGenSeries (t : ℕ) : _root_.PowerSeries ℤ :=
  _root_.PowerSeries.mk fun n ↦ (gSeq t n : ℤ)

/-- `n`-th coefficient of `huffmanGenSeries t` equals `(gSeq t n : ℤ)`. -/
@[simp]
theorem coeff_huffmanGenSeries (t n : ℕ) :
    _root_.PowerSeries.coeff n (huffmanGenSeries t) = (gSeq t n : ℤ) := by
  simp only [huffmanGenSeries, _root_.PowerSeries.coeff_mk]

/-- Partial sum up to `J` of the numerator of `\eqref{eq:power-series}`:
`N_{t, J}(q) = ∑_{j=0}^J (-1)^j q^{[j]_t} ∏_{i=1}^j q^{[i]_t} / (1 - q^{[i]_t})` in `ℤ⟦X⟧`. -/
noncomputable def huffmanNumPartial (t J : ℕ) : _root_.PowerSeries ℤ :=
  ∑ j ∈ Finset.range (J + 1),
    (-1 : _root_.PowerSeries ℤ) ^ j * _root_.PowerSeries.X ^ (hp t j) *
      shiftedGeomProdSeries t j

/-- `huffmanNumPartial t 0 = 1`. -/
@[simp]
theorem huffmanNumPartial_zero (t : ℕ) : huffmanNumPartial t 0 = 1 := by
  simp only [huffmanNumPartial, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, hp_zero,
    shiftedGeomProdSeries_zero, mul_one]

/-- Step equation for `huffmanNumPartial`. -/
theorem huffmanNumPartial_succ (t J : ℕ) :
    huffmanNumPartial t (J + 1) =
      huffmanNumPartial t J +
        (-1 : _root_.PowerSeries ℤ) ^ (J + 1) *
          (_root_.PowerSeries.X : _root_.PowerSeries ℤ) ^ (hp t (J + 1)) *
          shiftedGeomProdSeries t (J + 1) := by
  unfold huffmanNumPartial
  rw [Finset.sum_range_succ]

/-- `n`-th coefficient expansion of `huffmanNumPartial t J`. -/
theorem coeff_huffmanNumPartial (t J n : ℕ) :
    _root_.PowerSeries.coeff n (huffmanNumPartial t J) =
      ∑ j ∈ Finset.range (J + 1),
        _root_.PowerSeries.coeff n
          ((-1 : _root_.PowerSeries ℤ) ^ j *
            (_root_.PowerSeries.X : _root_.PowerSeries ℤ) ^ (hp t j) *
            shiftedGeomProdSeries t j) := by
  unfold huffmanNumPartial
  rw [map_sum]

/-- Partial sum up to `J` of the denominator of `\eqref{eq:power-series}`:
`D_{t, J}(q) = ∑_{j=0}^J (-1)^j ∏_{i=1}^j q^{[i]_t} / (1 - q^{[i]_t})` in `ℤ⟦X⟧`. -/
noncomputable def huffmanDenPartial (t J : ℕ) : _root_.PowerSeries ℤ :=
  ∑ j ∈ Finset.range (J + 1),
    (-1 : _root_.PowerSeries ℤ) ^ j * shiftedGeomProdSeries t j

/-- `huffmanDenPartial t 0 = 1`. -/
@[simp]
theorem huffmanDenPartial_zero (t : ℕ) : huffmanDenPartial t 0 = 1 := by
  simp only [huffmanDenPartial, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero,
    shiftedGeomProdSeries_zero, mul_one]

/-- Step equation for `huffmanDenPartial`. -/
theorem huffmanDenPartial_succ (t J : ℕ) :
    huffmanDenPartial t (J + 1) =
      huffmanDenPartial t J +
        (-1 : _root_.PowerSeries ℤ) ^ (J + 1) * shiftedGeomProdSeries t (J + 1) := by
  unfold huffmanDenPartial
  rw [Finset.sum_range_succ]

/-- `n`-th coefficient expansion of `huffmanDenPartial t J`. -/
theorem coeff_huffmanDenPartial (t J n : ℕ) :
    _root_.PowerSeries.coeff n (huffmanDenPartial t J) =
      ∑ j ∈ Finset.range (J + 1),
        _root_.PowerSeries.coeff n
          ((-1 : _root_.PowerSeries ℤ) ^ j * shiftedGeomProdSeries t j) := by
  unfold huffmanDenPartial
  rw [map_sum]

/-- Full numerator formal power series of `\eqref{eq:power-series}` in `ℤ⟦X⟧`
(`unit-fractions-calc-time.tex:551-552`). -/
noncomputable def huffmanNumSeries (t : ℕ) : _root_.PowerSeries ℤ :=
  _root_.PowerSeries.mk fun n ↦ _root_.PowerSeries.coeff n (huffmanNumPartial t n)

/-- `n`-th coefficient of `huffmanNumSeries t`. -/
@[simp]
theorem coeff_huffmanNumSeries (t n : ℕ) :
    _root_.PowerSeries.coeff n (huffmanNumSeries t) =
      _root_.PowerSeries.coeff n (huffmanNumPartial t n) := by
  simp only [huffmanNumSeries, _root_.PowerSeries.coeff_mk]

/-- Full denominator formal power series of `\eqref{eq:power-series}` in `ℤ⟦X⟧`
(`unit-fractions-calc-time.tex:553-554`). -/
noncomputable def huffmanDenSeries (t : ℕ) : _root_.PowerSeries ℤ :=
  _root_.PowerSeries.mk fun n ↦ _root_.PowerSeries.coeff n (huffmanDenPartial t n)

/-- `n`-th coefficient of `huffmanDenSeries t`. -/
@[simp]
theorem coeff_huffmanDenSeries (t n : ℕ) :
    _root_.PowerSeries.coeff n (huffmanDenSeries t) =
      _root_.PowerSeries.coeff n (huffmanDenPartial t n) := by
  simp only [huffmanDenSeries, _root_.PowerSeries.coeff_mk]

end Papers.arxiv_1901_11343

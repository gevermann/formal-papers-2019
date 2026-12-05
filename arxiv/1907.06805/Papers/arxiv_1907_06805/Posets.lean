module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Gargate, Michael Gargate, "Involutions
   on Incidence Algebras of Finite Posets", arXiv:1907.06805v1, https://arxiv.org/abs/1907.06805.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.BoundedOrder.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Finite Poset Carriers, Order Isomorphisms, and Opposite-Sign Pair Counts

Canonical finite poset carriers, partial order and interval instances, order isomorphisms,
opposite-sign pair count decompositions, and parity-binomial grouping identities supporting the
enumeration of involutions in incidence algebras of finite posets.

## Main declarations

- **Star posets**: `StarPoset`, `StarPoset.le`, `StarPoset.lt`, `StarPoset.instPartialOrder`,
  `StarPoset.instFintype`, `StarPoset.instLocallyFiniteOrder`, `StarPoset.card`,
  `starPosetOneOrderIso`.
- **Two-branch star posets**: `TwoBranchPoset`, `twoBranchRoot`, `twoBranchLeft`,
  `twoBranchRight`, `card_twoBranchPoset`.
- **Rhombus posets**: `RhombusPoset`, `RhombusPoset.le`, `RhombusPoset.lt`,
  `RhombusPoset.instPartialOrder`, `RhombusPoset.instBoundedOrder`, `RhombusPoset.instFintype`,
  `RhombusPoset.instLocallyFiniteOrder`, `RhombusPoset.card`.
- **Y posets**: `YPoset`, `YPoset.le`, `YPoset.lt`, `YPoset.instPartialOrder`,
  `YPoset.instFintype`, `YPoset.instLocallyFiniteOrder`, `YPoset.card`.
- **Four-element bipartite poset and ordinal-sum chains**: `Bipartite22Poset`, `OrdinalSumChain`,
  `ordinalSumChainOrderIso`.
- **Opposite-sign pair decompositions**: `posetOppPairs`, `card_posetOppPairs_orderIso`,
  `card_posetOppPairs_of_linearOrder`, `card_posetOppPairs_fin`, `card_posetOppPairs_starPoset`,
  `card_posetOppPairs_twoBranchPoset`, `card_posetOppPairs_rhombusPoset`,
  `card_posetOppPairs_yPoset`, `card_posetOppPairs_bipartite22Poset`,
  `card_posetOppPairs_ordinalSumChain`.
- **Parity-binomial grouping helpers**: `finBoolEquivFinset`, `sum_fin_bool_eq_sum_choose`,
  `sum_fin_bool_mul_eq_sum_choose`, `sum_range_choose_eq_parity`,
  `sum_range_choose_mul_eq_parity`, `sum_fin_bool_eq_parity`, `sum_fin_bool_mul_eq_parity`,
  `mul_sub_eq_sq_sub_sq_div_four`, `half_mul_sub_half`, `cross_opp_eq_mul_sub_div_two`,
  `cross_same_eq_mul_add_div_two`, `cross_half_left_opp_eq_mul_div_two`,
  `cross_half_right_opp_eq_mul_div_two`, `cross_half_both_opp_eq_mul_div_two`,
  `sum_starBranch_pow_eq`.

## Source correspondence

- `involutionsfiniteposet.tex` (`arXiv:1907.06805v1`):
  - `TwoBranchPoset`: Theorem 1.1
  - `StarPoset`: Theorem 1.2
  - `RhombusPoset`: Theorem 1.3
  - `YPoset`: Theorem 1.4
  - `Bipartite22Poset` and `OrdinalSumChain`: Section 2 examples (including Example 2.2)
  - `posetOppPairs` and parity-binomial grouping helpers: Proposition 3.1 and
    Section 4 involution-counting arguments.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1907_06805

/-! ### 1. Star Posets -/

/-- The finite star poset with a unique minimum `root` and `s` incomparable chain branches of
lengths `m 0, ..., m (s - 1)`. -/
inductive StarPoset {s : ℕ} (m : Fin s → ℕ) : Type
  | root : StarPoset m
  | branch (k : Fin s) (i : Fin (m k)) : StarPoset m
  deriving DecidableEq, Repr

namespace StarPoset

/-- Partial order relation on `StarPoset m`: `root` lies below every element, and `branch k i`
lies below `branch k' j` iff `k = k'` and `i.val ≤ j.val`. -/
def le {s : ℕ} {m : Fin s → ℕ} : StarPoset m → StarPoset m → Prop
  | root, _ => True
  | branch _ _, root => False
  | branch k i, branch k' j => k = k' ∧ i.val ≤ j.val

/-- Strict partial order relation on `StarPoset m`. -/
def lt {s : ℕ} {m : Fin s → ℕ} : StarPoset m → StarPoset m → Prop
  | root, root | branch _ _, root => False
  | root, branch _ _ => True
  | branch k i, branch k' j => k = k' ∧ i.val < j.val

/-- Decidable relation instance for `StarPoset.le`. -/
instance instDecidableRelLe {s : ℕ} (m : Fin s → ℕ) : DecidableRel (StarPoset.le (m := m))
  | root, _ => isTrue trivial
  | branch _ _, root => isFalse id
  | branch k i, branch k' j => inferInstanceAs (Decidable (k = k' ∧ i.val ≤ j.val))

/-- Partial order instance on `StarPoset m`. -/
instance instPartialOrder {s : ℕ} (m : Fin s → ℕ) : PartialOrder (StarPoset m) where
  le := StarPoset.le
  lt := StarPoset.lt
  le_refl x := by cases x <;> simp [StarPoset.le]
  le_trans x y z hxy hyz := by
    rcases x with _ | ⟨k, i⟩ <;> rcases y with _ | ⟨k', j⟩ <;> rcases z with _ | ⟨k'', l⟩
    · trivial
    · trivial
    · exact False.elim hyz
    · trivial
    · exact False.elim hxy
    · exact False.elim hxy
    · exact False.elim hyz
    · rcases hxy with ⟨rfl, hij⟩; rcases hyz with ⟨rfl, hjl⟩; exact ⟨rfl, hij.trans hjl⟩
  le_antisymm x y hxy hyx := by
    rcases x with _ | ⟨k, i⟩ <;> rcases y with _ | ⟨k', j⟩
    · rfl
    · exact absurd hyx id
    · exact absurd hxy id
    · rcases hxy with ⟨rfl, hij⟩; rcases hyx with ⟨_, hji⟩
      exact congrArg (branch k) (Fin.ext (le_antisymm hij hji))
  lt_iff_le_not_ge x y := by
    rcases x with _ | ⟨k, i⟩ <;> rcases y with _ | ⟨k', j⟩
    · simp [StarPoset.le, StarPoset.lt]
    · simp [StarPoset.le, StarPoset.lt]
    · simp [StarPoset.le, StarPoset.lt]
    · simp only [StarPoset.le, StarPoset.lt]; omega

/-- Decidable `≤` instance on `StarPoset m`. -/
instance instDecidableLE {s : ℕ} (m : Fin s → ℕ) : DecidableLE (StarPoset m) :=
  instDecidableRelLe m

/-- Decidable `<` instance on `StarPoset m`. -/
instance instDecidableLT {s : ℕ} (m : Fin s → ℕ) : DecidableLT (StarPoset m)
  | root, root | branch _ _, root => isFalse id
  | root, branch _ _ => isTrue trivial
  | branch k i, branch k' j => inferInstanceAs (Decidable (k = k' ∧ i.val < j.val))

/-- Bottom element instance on `StarPoset m` given by `root`. -/
instance instOrderBot {s : ℕ} (m : Fin s → ℕ) : OrderBot (StarPoset m) where
  bot := root
  bot_le _ := trivial

@[simp] theorem root_le {s : ℕ} {m : Fin s → ℕ} (x : StarPoset m) : (root : StarPoset m) ≤ x :=
  trivial
@[simp] theorem not_branch_le_root {s : ℕ} {m : Fin s → ℕ} (k : Fin s) (i : Fin (m k)) :
    ¬ (branch k i : StarPoset m) ≤ root := id
@[simp] theorem branch_le_branch_iff {s : ℕ} {m : Fin s → ℕ} (k k' : Fin s)
    (i : Fin (m k)) (j : Fin (m k')) :
    (branch k i : StarPoset m) ≤ branch k' j ↔ k = k' ∧ i.val ≤ j.val := Iff.rfl
theorem branch_le_branch_same {s : ℕ} {m : Fin s → ℕ} (k : Fin s) (i j : Fin (m k)) :
    (branch k i : StarPoset m) ≤ branch k j ↔ i ≤ j := by simp
theorem not_root_lt_root {s : ℕ} {m : Fin s → ℕ} : ¬ (root : StarPoset m) < root := id
@[simp] theorem root_lt_branch {s : ℕ} {m : Fin s → ℕ} (k : Fin s) (i : Fin (m k)) :
    (root : StarPoset m) < branch k i := trivial
@[simp] theorem not_branch_lt_root {s : ℕ} {m : Fin s → ℕ} (k : Fin s) (i : Fin (m k)) :
    ¬ (branch k i : StarPoset m) < root := id
@[simp] theorem branch_lt_branch_iff {s : ℕ} {m : Fin s → ℕ} (k k' : Fin s)
    (i : Fin (m k)) (j : Fin (m k')) :
    (branch k i : StarPoset m) < branch k' j ↔ k = k' ∧ i.val < j.val := Iff.rfl
theorem branch_lt_branch_same {s : ℕ} {m : Fin s → ℕ} (k : Fin s) (i j : Fin (m k)) :
    (branch k i : StarPoset m) < branch k j ↔ i < j := by simp

/-- Canonical equivalence between `StarPoset m` and `Unit ⊕ Σ k : Fin s, Fin (m k)`. -/
def equivSum {s : ℕ} (m : Fin s → ℕ) : StarPoset m ≃ Unit ⊕ (Σ k : Fin s, Fin (m k)) where
  toFun | root => Sum.inl () | branch k i => Sum.inr ⟨k, i⟩
  invFun | Sum.inl () => root | Sum.inr ⟨k, i⟩ => branch k i
  left_inv x := by cases x <;> rfl
  right_inv y := by rcases y with ⟨⟩ | ⟨k, i⟩ <;> rfl

/-- Finite type instance on `StarPoset m`. -/
instance instFintype {s : ℕ} (m : Fin s → ℕ) : Fintype (StarPoset m) :=
  Fintype.ofEquiv _ (equivSum m).symm

/-- Cardinality of `StarPoset m` equals `1 + ∑ k, m k`. -/
@[simp] theorem card {s : ℕ} (m : Fin s → ℕ) :
    Fintype.card (StarPoset m) = 1 + ∑ k : Fin s, m k := by
  rw [Fintype.card_congr (equivSum m), Fintype.card_sum, Fintype.card_unique, Fintype.card_sigma]
  simp

/-- Locally finite order instance on `StarPoset m`. -/
instance instLocallyFiniteOrder {s : ℕ} (m : Fin s → ℕ) : LocallyFiniteOrder (StarPoset m) where
  finsetIcc x y := Finset.univ.filter fun z ↦ x ≤ z ∧ z ≤ y
  finsetIco x y := Finset.univ.filter fun z ↦ x ≤ z ∧ z < y
  finsetIoc x y := Finset.univ.filter fun z ↦ x < z ∧ z ≤ y
  finsetIoo x y := Finset.univ.filter fun z ↦ x < z ∧ z < y
  finset_mem_Icc _ _ _ := by simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  finset_mem_Ico _ _ _ := by simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  finset_mem_Ioc _ _ _ := by simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  finset_mem_Ioo _ _ _ := by simp only [Finset.mem_filter, Finset.mem_univ, true_and]

end StarPoset

/-- Order isomorphism between a one-branch star poset `StarPoset (fun _ : Fin 1 ↦ m₀)` and the
finite chain `Fin (m₀ + 1)`. -/
def starPosetOneOrderIso (m₀ : ℕ) : StarPoset (fun _ : Fin 1 ↦ m₀) ≃o Fin (m₀ + 1) where
  toFun | .root => 0 | .branch _ i => i.succ
  invFun := Fin.cases .root (fun i ↦ .branch 0 i)
  left_inv x := by
    rcases x with _ | ⟨k, i⟩
    · rfl
    · rw [Fin.eq_zero k]; rfl
  right_inv y := Fin.cases rfl (fun _ ↦ rfl) y
  map_rel_iff' {x y} := by
    rcases x with _ | ⟨k, i⟩ <;> rcases y with _ | ⟨k', j⟩
    · simp
    · simp
    · simp
    · rw [Fin.eq_zero k, Fin.eq_zero k']; simp

/-! ### 2. Two-Branch Star Posets -/

/-- Two-branch star poset with minimum `twoBranchRoot` and two incomparable chains of lengths
`n` and `m`. -/
abbrev TwoBranchPoset (n m : ℕ) : Type := StarPoset ![n, m]

/-- The unique minimum element of `TwoBranchPoset n m`. -/
abbrev twoBranchRoot {n m : ℕ} : TwoBranchPoset n m := StarPoset.root

/-- The `i`-th element on the first branch of `TwoBranchPoset n m`. -/
abbrev twoBranchLeft {n m : ℕ} (i : Fin n) : TwoBranchPoset n m := StarPoset.branch 0 i

/-- The `j`-th element on the second branch of `TwoBranchPoset n m`. -/
abbrev twoBranchRight {n m : ℕ} (j : Fin m) : TwoBranchPoset n m := StarPoset.branch 1 j

/-- Cardinality of `TwoBranchPoset n m` equals `1 + n + m`. -/
theorem card_twoBranchPoset (n m : ℕ) : Fintype.card (TwoBranchPoset n m) = 1 + n + m := by
  rw [StarPoset.card, Fin.sum_univ_two]; simp [Nat.add_assoc]

theorem twoBranchRoot_le {n m : ℕ} (x : TwoBranchPoset n m) : twoBranchRoot ≤ x := trivial
theorem not_twoBranchLeft_le_root {n m : ℕ} (i : Fin n) :
    ¬ twoBranchLeft (m := m) i ≤ twoBranchRoot := id
theorem not_twoBranchRight_le_root {n m : ℕ} (j : Fin m) :
    ¬ twoBranchRight (n := n) j ≤ twoBranchRoot := id
theorem twoBranchLeft_le_twoBranchLeft {n m : ℕ} (i i' : Fin n) :
    twoBranchLeft (m := m) i ≤ twoBranchLeft i' ↔ i ≤ i' :=
  StarPoset.branch_le_branch_same (m := ![n, m]) 0 i i'
theorem not_twoBranchLeft_le_twoBranchRight {n m : ℕ} (i : Fin n) (j : Fin m) :
    ¬ twoBranchLeft i ≤ twoBranchRight j := by rintro ⟨h, _⟩; exact absurd h (by decide)
theorem not_twoBranchRight_le_twoBranchLeft {n m : ℕ} (j : Fin m) (i : Fin n) :
    ¬ twoBranchRight j ≤ twoBranchLeft i := by rintro ⟨h, _⟩; exact absurd h (by decide)
theorem twoBranchRight_le_twoBranchRight {n m : ℕ} (j j' : Fin m) :
    twoBranchRight (n := n) j ≤ twoBranchRight j' ↔ j ≤ j' :=
  StarPoset.branch_le_branch_same (m := ![n, m]) 1 j j'
theorem twoBranchRoot_lt_twoBranchLeft {n m : ℕ} (i : Fin n) :
    (twoBranchRoot : TwoBranchPoset n m) < twoBranchLeft i := trivial
theorem twoBranchRoot_lt_twoBranchRight {n m : ℕ} (j : Fin m) :
    (twoBranchRoot : TwoBranchPoset n m) < twoBranchRight j := trivial
theorem not_twoBranchLeft_lt_root {n m : ℕ} (i : Fin n) :
    ¬ twoBranchLeft (m := m) i < twoBranchRoot := id
theorem not_twoBranchRight_lt_root {n m : ℕ} (j : Fin m) :
    ¬ twoBranchRight (n := n) j < twoBranchRoot := id
theorem twoBranchLeft_lt_twoBranchLeft {n m : ℕ} (i i' : Fin n) :
    twoBranchLeft (m := m) i < twoBranchLeft i' ↔ i < i' :=
  StarPoset.branch_lt_branch_same (m := ![n, m]) 0 i i'
theorem not_twoBranchLeft_lt_twoBranchRight {n m : ℕ} (i : Fin n) (j : Fin m) :
    ¬ twoBranchLeft i < twoBranchRight j := by rintro ⟨h, _⟩; exact absurd h (by decide)
theorem not_twoBranchRight_lt_twoBranchLeft {n m : ℕ} (j : Fin m) (i : Fin n) :
    ¬ twoBranchRight j < twoBranchLeft i := by rintro ⟨h, _⟩; exact absurd h (by decide)
theorem twoBranchRight_lt_twoBranchRight {n m : ℕ} (j j' : Fin m) :
    twoBranchRight (n := n) j < twoBranchRight j' ↔ j < j' :=
  StarPoset.branch_lt_branch_same (m := ![n, m]) 1 j j'

/-! ### 3. Rhombus Posets -/

/-- The rhombus poset with unique minimum `bot`, unique maximum `top`, and two incomparable
internal chains `left` (of length `n`) and `right` (of length `m`). -/
inductive RhombusPoset (n m : ℕ) : Type
  | bot : RhombusPoset n m
  | left (i : Fin n) : RhombusPoset n m
  | right (j : Fin m) : RhombusPoset n m
  | top : RhombusPoset n m
  deriving DecidableEq, Repr

namespace RhombusPoset

/-- Partial order relation on `RhombusPoset n m`. -/
def le {n m : ℕ} : RhombusPoset n m → RhombusPoset n m → Prop
  | bot, _ | _, top => True
  | left i, left i' => i ≤ i'
  | right j, right j' => j ≤ j'
  | _, _ => False

/-- Strict partial order relation on `RhombusPoset n m`. -/
def lt {n m : ℕ} : RhombusPoset n m → RhombusPoset n m → Prop
  | bot, left _ | bot, right _ | bot, top | left _, top | right _, top => True
  | left i, left i' => i < i'
  | right j, right j' => j < j'
  | _, _ => False

/-- Decidable relation instance for `RhombusPoset.le`. -/
instance instDecidableRelLe {n m : ℕ} : DecidableRel (RhombusPoset.le (n := n) (m := m))
  | bot, _ | left _, top | right _, top | top, top => isTrue trivial
  | left i, left i' => inferInstanceAs (Decidable (i ≤ i'))
  | right j, right j' => inferInstanceAs (Decidable (j ≤ j'))
  | left _, bot | left _, right _ | right _, bot | right _, left _
  | top, bot | top, left _ | top, right _ => isFalse id

/-- Partial order instance on `RhombusPoset n m`. -/
instance instPartialOrder {n m : ℕ} : PartialOrder (RhombusPoset n m) where
  le := RhombusPoset.le
  lt := RhombusPoset.lt
  le_refl x := by cases x <;> simp [RhombusPoset.le]
  le_trans x y z hxy hyz := by
    rcases x with _ | i | j | _ <;> rcases y with _ | i' | j' | _ <;>
      rcases z with _ | i'' | j'' | _
    all_goals first | trivial | exact le_trans hxy hyz
  le_antisymm x y hxy hyx := by
    rcases x with _ | i | j | _ <;> rcases y with _ | i' | j' | _
    all_goals first
      | rfl | exact absurd hxy id | exact absurd hyx id
      | exact congrArg left (le_antisymm hxy hyx)
      | exact congrArg right (le_antisymm hxy hyx)
  lt_iff_le_not_ge x y := by
    rcases x with _ | i | j | _ <;> rcases y with _ | i' | j' | _ <;>
      simp only [LE.le, LT.lt, RhombusPoset.le, RhombusPoset.lt]
    all_goals first
      | exact @lt_iff_le_not_ge (Fin n) _ i i'
      | exact @lt_iff_le_not_ge (Fin m) _ j j'
      | decide

/-- Decidable `≤` instance on `RhombusPoset n m`. -/
instance instDecidableLE {n m : ℕ} : DecidableLE (RhombusPoset n m) := instDecidableRelLe

/-- Decidable `<` instance on `RhombusPoset n m`. -/
instance instDecidableLT {n m : ℕ} : DecidableLT (RhombusPoset n m)
  | bot, left _ | bot, right _ | bot, top | left _, top | right _, top => isTrue trivial
  | left i, left i' => inferInstanceAs (Decidable (i < i'))
  | right j, right j' => inferInstanceAs (Decidable (j < j'))
  | bot, bot | left _, bot | left _, right _ | right _, bot | right _, left _
  | top, bot | top, left _ | top, right _ | top, top => isFalse id

/-- Bounded order instance on `RhombusPoset n m` with minimum `bot` and maximum `top`. -/
instance instBoundedOrder {n m : ℕ} : BoundedOrder (RhombusPoset n m) where
  bot := bot
  bot_le _ := trivial
  top := top
  le_top x := by cases x <;> trivial

@[simp] theorem not_left_le_bot {n m : ℕ} (i : Fin n) : ¬ (left i : RhombusPoset n m) ≤ bot := id
@[simp] theorem not_right_le_bot {n m : ℕ} (j : Fin m) : ¬ (right j : RhombusPoset n m) ≤ bot := id
@[simp] theorem not_top_le_bot {n m : ℕ} : ¬ (top : RhombusPoset n m) ≤ bot := id
@[simp] theorem not_top_le_left {n m : ℕ} (i : Fin n) : ¬ (top : RhombusPoset n m) ≤ left i := id
@[simp] theorem not_top_le_right {n m : ℕ} (j : Fin m) : ¬ (top : RhombusPoset n m) ≤ right j := id
@[simp] theorem left_le_left_iff {n m : ℕ} (i i' : Fin n) :
    (left i : RhombusPoset n m) ≤ left i' ↔ i ≤ i' := Iff.rfl
@[simp] theorem right_le_right_iff {n m : ℕ} (j j' : Fin m) :
    (right j : RhombusPoset n m) ≤ right j' ↔ j ≤ j' := Iff.rfl
@[simp] theorem not_left_le_right {n m : ℕ} (i : Fin n) (j : Fin m) :
    ¬ (left i : RhombusPoset n m) ≤ right j := id
@[simp] theorem not_right_le_left {n m : ℕ} (j : Fin m) (i : Fin n) :
    ¬ (right j : RhombusPoset n m) ≤ left i := id
@[simp] theorem bot_lt_left {n m : ℕ} (i : Fin n) : (bot : RhombusPoset n m) < left i := trivial
@[simp] theorem bot_lt_right {n m : ℕ} (j : Fin m) : (bot : RhombusPoset n m) < right j := trivial
@[simp] theorem bot_lt_top {n m : ℕ} : (bot : RhombusPoset n m) < top := trivial
@[simp] theorem left_lt_top {n m : ℕ} (i : Fin n) : (left i : RhombusPoset n m) < top := trivial
@[simp] theorem right_lt_top {n m : ℕ} (j : Fin m) : (right j : RhombusPoset n m) < top := trivial
@[simp] theorem left_lt_left_iff {n m : ℕ} (i i' : Fin n) :
    (left i : RhombusPoset n m) < left i' ↔ i < i' := Iff.rfl
@[simp] theorem right_lt_right_iff {n m : ℕ} (j j' : Fin m) :
    (right j : RhombusPoset n m) < right j' ↔ j < j' := Iff.rfl
@[simp] theorem not_left_lt_right {n m : ℕ} (i : Fin n) (j : Fin m) :
    ¬ (left i : RhombusPoset n m) < right j := id
@[simp] theorem not_right_lt_left {n m : ℕ} (j : Fin m) (i : Fin n) :
    ¬ (right j : RhombusPoset n m) < left i := id
@[simp] theorem not_left_lt_bot {n m : ℕ} (i : Fin n) : ¬ (left i : RhombusPoset n m) < bot := id
@[simp] theorem not_right_lt_bot {n m : ℕ} (j : Fin m) : ¬ (right j : RhombusPoset n m) < bot := id
@[simp] theorem not_top_lt_bot {n m : ℕ} : ¬ (top : RhombusPoset n m) < bot := id
@[simp] theorem not_top_lt_left {n m : ℕ} (i : Fin n) : ¬ (top : RhombusPoset n m) < left i := id
@[simp] theorem not_top_lt_right {n m : ℕ} (j : Fin m) : ¬ (top : RhombusPoset n m) < right j := id

/-- Canonical equivalence between `RhombusPoset n m` and `(Unit ⊕ Unit) ⊕ (Fin n ⊕ Fin m)`. -/
def equivSum (n m : ℕ) : RhombusPoset n m ≃ (Unit ⊕ Unit) ⊕ (Fin n ⊕ Fin m) where
  toFun
    | bot => Sum.inl (Sum.inl ()) | top => Sum.inl (Sum.inr ())
    | left i => Sum.inr (Sum.inl i) | right j => Sum.inr (Sum.inr j)
  invFun
    | Sum.inl (Sum.inl ()) => bot | Sum.inl (Sum.inr ()) => top
    | Sum.inr (Sum.inl i) => left i | Sum.inr (Sum.inr j) => right j
  left_inv x := by cases x <;> rfl
  right_inv y := by rcases y with (⟨⟩ | ⟨⟩) | (i | j) <;> rfl

/-- Finite type instance on `RhombusPoset n m`. -/
instance instFintype (n m : ℕ) : Fintype (RhombusPoset n m) :=
  Fintype.ofEquiv _ (equivSum n m).symm

/-- Cardinality of `RhombusPoset n m` equals `n + m + 2`. -/
@[simp] theorem card (n m : ℕ) : Fintype.card (RhombusPoset n m) = n + m + 2 := by
  rw [Fintype.card_congr (equivSum n m)]; simp; omega

/-- Locally finite order instance on `RhombusPoset n m`. -/
instance instLocallyFiniteOrder (n m : ℕ) : LocallyFiniteOrder (RhombusPoset n m) :=
  LocallyFiniteOrder.ofIcc' (RhombusPoset n m)
    (fun x y ↦ Finset.univ.filter fun z ↦ x ≤ z ∧ z ≤ y)
    (fun _ _ _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and])

end RhombusPoset

/-! ### 4. Y Posets -/

/-- The Y poset consisting of a lower chain `stem` of length `n` below two incomparable upper
chains `leftBranch` of length `m` and `rightBranch` of length `l`. -/
inductive YPoset (n m l : ℕ) : Type
  | stem (i : Fin n) : YPoset n m l
  | leftBranch (j : Fin m) : YPoset n m l
  | rightBranch (k : Fin l) : YPoset n m l
  deriving DecidableEq, Repr

namespace YPoset

/-- Partial order relation on `YPoset n m l`. -/
def le {n m l : ℕ} : YPoset n m l → YPoset n m l → Prop
  | stem i, stem i' => i ≤ i'
  | stem _, leftBranch _ | stem _, rightBranch _ => True
  | leftBranch j, leftBranch j' => j ≤ j'
  | rightBranch k, rightBranch k' => k ≤ k'
  | _, _ => False

/-- Strict partial order relation on `YPoset n m l`. -/
def lt {n m l : ℕ} : YPoset n m l → YPoset n m l → Prop
  | stem i, stem i' => i < i'
  | stem _, leftBranch _ | stem _, rightBranch _ => True
  | leftBranch j, leftBranch j' => j < j'
  | rightBranch k, rightBranch k' => k < k'
  | _, _ => False

/-- Decidable relation instance for `YPoset.le`. -/
instance instDecidableRelLe {n m l : ℕ} : DecidableRel (YPoset.le (n := n) (m := m) (l := l))
  | stem i, stem i' => inferInstanceAs (Decidable (i ≤ i'))
  | stem _, leftBranch _ | stem _, rightBranch _ => isTrue trivial
  | leftBranch j, leftBranch j' => inferInstanceAs (Decidable (j ≤ j'))
  | rightBranch k, rightBranch k' => inferInstanceAs (Decidable (k ≤ k'))
  | leftBranch _, stem _ | leftBranch _, rightBranch _
  | rightBranch _, stem _ | rightBranch _, leftBranch _ => isFalse id

/-- Partial order instance on `YPoset n m l`. -/
instance instPartialOrder {n m l : ℕ} : PartialOrder (YPoset n m l) where
  le := YPoset.le
  lt := YPoset.lt
  le_refl x := by cases x <;> simp [YPoset.le]
  le_trans x y z hxy hyz := by
    rcases x with i | j | k <;> rcases y with i' | j' | k' <;>
      rcases z with i'' | j'' | k''
    all_goals first | trivial | exact le_trans hxy hyz
  le_antisymm x y hxy hyx := by
    rcases x with i | j | k <;> rcases y with i' | j' | k'
    all_goals first
      | exact absurd hxy id | exact absurd hyx id
      | exact congrArg stem (le_antisymm hxy hyx)
      | exact congrArg leftBranch (le_antisymm hxy hyx)
      | exact congrArg rightBranch (le_antisymm hxy hyx)
  lt_iff_le_not_ge x y := by
    rcases x with i | j | k <;> rcases y with i' | j' | k' <;>
      simp only [LE.le, LT.lt, YPoset.le, YPoset.lt]
    all_goals first
      | exact @lt_iff_le_not_ge (Fin n) _ i i'
      | exact @lt_iff_le_not_ge (Fin m) _ j j'
      | exact @lt_iff_le_not_ge (Fin l) _ k k'
      | decide

/-- Decidable `≤` instance on `YPoset n m l`. -/
instance instDecidableLE {n m l : ℕ} : DecidableLE (YPoset n m l) := instDecidableRelLe

/-- Decidable `<` instance on `YPoset n m l`. -/
instance instDecidableLT {n m l : ℕ} : DecidableLT (YPoset n m l)
  | stem i, stem i' => inferInstanceAs (Decidable (i < i'))
  | stem _, leftBranch _ | stem _, rightBranch _ => isTrue trivial
  | leftBranch j, leftBranch j' => inferInstanceAs (Decidable (j < j'))
  | rightBranch k, rightBranch k' => inferInstanceAs (Decidable (k < k'))
  | leftBranch _, stem _ | leftBranch _, rightBranch _
  | rightBranch _, stem _ | rightBranch _, leftBranch _ => isFalse id

@[simp] theorem stem_le_stem_iff {n m l : ℕ} (i i' : Fin n) :
    (stem i : YPoset n m l) ≤ stem i' ↔ i ≤ i' := Iff.rfl
@[simp] theorem stem_le_leftBranch {n m l : ℕ} (i : Fin n) (j : Fin m) :
    (stem i : YPoset n m l) ≤ leftBranch j := trivial
@[simp] theorem stem_le_rightBranch {n m l : ℕ} (i : Fin n) (k : Fin l) :
    (stem i : YPoset n m l) ≤ rightBranch k := trivial
@[simp] theorem not_leftBranch_le_stem {n m l : ℕ} (j : Fin m) (i : Fin n) :
    ¬ (leftBranch j : YPoset n m l) ≤ stem i := id
@[simp] theorem not_rightBranch_le_stem {n m l : ℕ} (k : Fin l) (i : Fin n) :
    ¬ (rightBranch k : YPoset n m l) ≤ stem i := id
@[simp] theorem leftBranch_le_leftBranch_iff {n m l : ℕ} (j j' : Fin m) :
    (leftBranch j : YPoset n m l) ≤ leftBranch j' ↔ j ≤ j' := Iff.rfl
@[simp] theorem rightBranch_le_rightBranch_iff {n m l : ℕ} (k k' : Fin l) :
    (rightBranch k : YPoset n m l) ≤ rightBranch k' ↔ k ≤ k' := Iff.rfl
@[simp] theorem not_leftBranch_le_rightBranch {n m l : ℕ} (j : Fin m) (k : Fin l) :
    ¬ (leftBranch j : YPoset n m l) ≤ rightBranch k := id
@[simp] theorem not_rightBranch_le_leftBranch {n m l : ℕ} (k : Fin l) (j : Fin m) :
    ¬ (rightBranch k : YPoset n m l) ≤ leftBranch j := id
@[simp] theorem stem_lt_stem_iff {n m l : ℕ} (i i' : Fin n) :
    (stem i : YPoset n m l) < stem i' ↔ i < i' := Iff.rfl
@[simp] theorem stem_lt_leftBranch {n m l : ℕ} (i : Fin n) (j : Fin m) :
    (stem i : YPoset n m l) < leftBranch j := trivial
@[simp] theorem stem_lt_rightBranch {n m l : ℕ} (i : Fin n) (k : Fin l) :
    (stem i : YPoset n m l) < rightBranch k := trivial
@[simp] theorem not_leftBranch_lt_stem {n m l : ℕ} (j : Fin m) (i : Fin n) :
    ¬ (leftBranch j : YPoset n m l) < stem i := id
@[simp] theorem not_rightBranch_lt_stem {n m l : ℕ} (k : Fin l) (i : Fin n) :
    ¬ (rightBranch k : YPoset n m l) < stem i := id
@[simp] theorem leftBranch_lt_leftBranch_iff {n m l : ℕ} (j j' : Fin m) :
    (leftBranch j : YPoset n m l) < leftBranch j' ↔ j < j' := Iff.rfl
@[simp] theorem rightBranch_lt_rightBranch_iff {n m l : ℕ} (k k' : Fin l) :
    (rightBranch k : YPoset n m l) < rightBranch k' ↔ k < k' := Iff.rfl
@[simp] theorem not_leftBranch_lt_rightBranch {n m l : ℕ} (j : Fin m) (k : Fin l) :
    ¬ (leftBranch j : YPoset n m l) < rightBranch k := id
@[simp] theorem not_rightBranch_lt_leftBranch {n m l : ℕ} (k : Fin l) (j : Fin m) :
    ¬ (rightBranch k : YPoset n m l) < leftBranch j := id

/-- Canonical equivalence between `YPoset n m l` and `Fin n ⊕ (Fin m ⊕ Fin l)`. -/
def equivSum (n m l : ℕ) : YPoset n m l ≃ Fin n ⊕ (Fin m ⊕ Fin l) where
  toFun
    | stem i => Sum.inl i | leftBranch j => Sum.inr (Sum.inl j)
    | rightBranch k => Sum.inr (Sum.inr k)
  invFun
    | Sum.inl i => stem i | Sum.inr (Sum.inl j) => leftBranch j
    | Sum.inr (Sum.inr k) => rightBranch k
  left_inv x := by cases x <;> rfl
  right_inv y := by rcases y with i | (j | k) <;> rfl

/-- Finite type instance on `YPoset n m l`. -/
instance instFintype (n m l : ℕ) : Fintype (YPoset n m l) :=
  Fintype.ofEquiv _ (equivSum n m l).symm

/-- Cardinality of `YPoset n m l` equals `n + m + l`. -/
@[simp] theorem card (n m l : ℕ) : Fintype.card (YPoset n m l) = n + m + l := by
  rw [Fintype.card_congr (equivSum n m l)]; simp [Nat.add_assoc]

/-- Locally finite order instance on `YPoset n m l`. -/
instance instLocallyFiniteOrder (n m l : ℕ) : LocallyFiniteOrder (YPoset n m l) :=
  LocallyFiniteOrder.ofIcc' (YPoset n m l)
    (fun x y ↦ Finset.univ.filter fun z ↦ x ≤ z ∧ z ≤ y)
    (fun _ _ _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and])

end YPoset

/-! ### 5. Four-Element Bipartite Poset and Ordinal-Sum Chains -/

/-- The four-element poset `{x₁, x₂, x₃, x₄}` with `x₁, x₂ ≤ x₃, x₄` and no other strict
comparabilities. -/
inductive Bipartite22Poset : Type
  | x1 | x2 | x3 | x4
  deriving DecidableEq, Repr

namespace Bipartite22Poset

/-- Boolean decision function for `Bipartite22Poset` order comparison. -/
def leBool : Bipartite22Poset → Bipartite22Poset → Bool
  | x1, x1 | x1, x3 | x1, x4 | x2, x2 | x2, x3 | x2, x4 | x3, x3 | x4, x4 => true
  | _, _ => false

/-- Boolean decision function for strict `Bipartite22Poset` order comparison. -/
def ltBool : Bipartite22Poset → Bipartite22Poset → Bool
  | x1, x3 | x1, x4 | x2, x3 | x2, x4 => true
  | _, _ => false

/-- Partial order instance on `Bipartite22Poset`. -/
instance instPartialOrder : PartialOrder Bipartite22Poset where
  le x y := leBool x y = true
  lt x y := ltBool x y = true
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide
  lt_iff_le_not_ge x y := by cases x <;> cases y <;> decide

/-- Decidable `≤` instance on `Bipartite22Poset`. -/
instance instDecidableLE : DecidableLE Bipartite22Poset :=
  fun x y ↦ inferInstanceAs (Decidable (leBool x y = true))

/-- Decidable `<` instance on `Bipartite22Poset`. -/
instance instDecidableLT : DecidableLT Bipartite22Poset :=
  fun x y ↦ inferInstanceAs (Decidable (ltBool x y = true))

@[simp] theorem le_iff_leBool (x y : Bipartite22Poset) : x ≤ y ↔ leBool x y = true := Iff.rfl
@[simp] theorem lt_iff_ltBool (x y : Bipartite22Poset) : x < y ↔ ltBool x y = true := Iff.rfl

/-- Canonical equivalence between `Bipartite22Poset` and `Fin 4`. -/
def equivFin4 : Bipartite22Poset ≃ Fin 4 where
  toFun | x1 => 0 | x2 => 1 | x3 => 2 | x4 => 3
  invFun | ⟨0, _⟩ => x1 | ⟨1, _⟩ => x2 | ⟨2, _⟩ => x3 | ⟨3, _⟩ => x4
  left_inv x := by cases x <;> rfl
  right_inv y := by
    rcases y with ⟨k, hk⟩; rcases k with _ | _ | _ | _ | k <;> [rfl; rfl; rfl; rfl; omega]

/-- Finite type instance on `Bipartite22Poset`. -/
instance instFintype : Fintype Bipartite22Poset :=
  Fintype.ofEquiv _ equivFin4.symm

/-- Cardinality of `Bipartite22Poset` equals `4`. -/
@[simp] theorem card : Fintype.card Bipartite22Poset = 4 := by
  rw [Fintype.card_congr equivFin4, Fintype.card_fin]

/-- Locally finite order instance on `Bipartite22Poset`. -/
instance instLocallyFiniteOrder : LocallyFiniteOrder Bipartite22Poset :=
  LocallyFiniteOrder.ofIcc' Bipartite22Poset
    (fun x y ↦ Finset.univ.filter fun z ↦ x ≤ z ∧ z ≤ y)
    (fun _ _ _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and])

end Bipartite22Poset

/-- The ordinal sum of two finite chains `Fin n` and `Fin m`. -/
inductive OrdinalSumChain (n m : ℕ) : Type
  | lower (i : Fin n) : OrdinalSumChain n m
  | upper (j : Fin m) : OrdinalSumChain n m
  deriving DecidableEq, Repr

namespace OrdinalSumChain

/-- Partial order relation on `OrdinalSumChain n m`. -/
def le {n m : ℕ} : OrdinalSumChain n m → OrdinalSumChain n m → Prop
  | lower i, lower i' => i ≤ i'
  | lower _, upper _ => True
  | upper _, lower _ => False
  | upper j, upper j' => j ≤ j'

/-- Strict partial order relation on `OrdinalSumChain n m`. -/
def lt {n m : ℕ} : OrdinalSumChain n m → OrdinalSumChain n m → Prop
  | lower i, lower i' => i < i'
  | lower _, upper _ => True
  | upper _, lower _ => False
  | upper j, upper j' => j < j'

/-- Decidable relation instance for `OrdinalSumChain.le`. -/
instance instDecidableRelLe {n m : ℕ} : DecidableRel (OrdinalSumChain.le (n := n) (m := m))
  | lower i, lower i' => inferInstanceAs (Decidable (i ≤ i'))
  | lower _, upper _ => isTrue trivial
  | upper _, lower _ => isFalse id
  | upper j, upper j' => inferInstanceAs (Decidable (j ≤ j'))

/-- Partial order instance on `OrdinalSumChain n m`. -/
instance instPartialOrder {n m : ℕ} : PartialOrder (OrdinalSumChain n m) where
  le := OrdinalSumChain.le
  lt := OrdinalSumChain.lt
  le_refl x := by cases x <;> simp [OrdinalSumChain.le]
  le_trans x y z hxy hyz := by
    rcases x with i | j <;> rcases y with i' | j' <;> rcases z with i'' | j''
    all_goals first | trivial | exact le_trans hxy hyz
  le_antisymm x y hxy hyx := by
    rcases x with i | j <;> rcases y with i' | j'
    all_goals first
      | exact absurd hxy id | exact absurd hyx id
      | exact congrArg lower (le_antisymm hxy hyx)
      | exact congrArg upper (le_antisymm hxy hyx)
  lt_iff_le_not_ge x y := by
    rcases x with i | j <;> rcases y with i' | j' <;>
      simp only [LE.le, LT.lt, OrdinalSumChain.le, OrdinalSumChain.lt]
    all_goals first
      | exact @lt_iff_le_not_ge (Fin n) _ i i'
      | exact @lt_iff_le_not_ge (Fin m) _ j j'
      | decide

/-- Decidable `≤` instance on `OrdinalSumChain n m`. -/
instance instDecidableLE {n m : ℕ} : DecidableLE (OrdinalSumChain n m) := instDecidableRelLe

/-- Decidable `<` instance on `OrdinalSumChain n m`. -/
instance instDecidableLT {n m : ℕ} : DecidableLT (OrdinalSumChain n m)
  | lower i, lower i' => inferInstanceAs (Decidable (i < i'))
  | lower _, upper _ => isTrue trivial
  | upper _, lower _ => isFalse id
  | upper j, upper j' => inferInstanceAs (Decidable (j < j'))

@[simp] theorem lower_le_lower_iff {n m : ℕ} (i i' : Fin n) :
    (lower i : OrdinalSumChain n m) ≤ lower i' ↔ i ≤ i' := Iff.rfl
@[simp] theorem lower_le_upper {n m : ℕ} (i : Fin n) (j : Fin m) :
    (lower i : OrdinalSumChain n m) ≤ upper j := trivial
@[simp] theorem not_upper_le_lower {n m : ℕ} (j : Fin m) (i : Fin n) :
    ¬ (upper j : OrdinalSumChain n m) ≤ lower i := id
@[simp] theorem upper_le_upper_iff {n m : ℕ} (j j' : Fin m) :
    (upper j : OrdinalSumChain n m) ≤ upper j' ↔ j ≤ j' := Iff.rfl
@[simp] theorem lower_lt_lower_iff {n m : ℕ} (i i' : Fin n) :
    (lower i : OrdinalSumChain n m) < lower i' ↔ i < i' := Iff.rfl
@[simp] theorem lower_lt_upper {n m : ℕ} (i : Fin n) (j : Fin m) :
    (lower i : OrdinalSumChain n m) < upper j := trivial
@[simp] theorem not_upper_lt_lower {n m : ℕ} (j : Fin m) (i : Fin n) :
    ¬ (upper j : OrdinalSumChain n m) < lower i := id
@[simp] theorem upper_lt_upper_iff {n m : ℕ} (j j' : Fin m) :
    (upper j : OrdinalSumChain n m) < upper j' ↔ j < j' := Iff.rfl

/-- Canonical equivalence between `OrdinalSumChain n m` and `Fin n ⊕ Fin m`. -/
def equivSum (n m : ℕ) : OrdinalSumChain n m ≃ Fin n ⊕ Fin m where
  toFun | lower i => Sum.inl i | upper j => Sum.inr j
  invFun | Sum.inl i => lower i | Sum.inr j => upper j
  left_inv x := by cases x <;> rfl
  right_inv y := by cases y <;> rfl

/-- Finite type instance on `OrdinalSumChain n m`. -/
instance instFintype (n m : ℕ) : Fintype (OrdinalSumChain n m) :=
  Fintype.ofEquiv _ (equivSum n m).symm

/-- Cardinality of `OrdinalSumChain n m` equals `n + m`. -/
@[simp] theorem card (n m : ℕ) : Fintype.card (OrdinalSumChain n m) = n + m := by
  rw [Fintype.card_congr (equivSum n m), Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]

/-- Locally finite order instance on `OrdinalSumChain n m`. -/
instance instLocallyFiniteOrder (n m : ℕ) : LocallyFiniteOrder (OrdinalSumChain n m) :=
  LocallyFiniteOrder.ofIcc' (OrdinalSumChain n m)
    (fun x y ↦ Finset.univ.filter fun z ↦ x ≤ z ∧ z ≤ y)
    (fun _ _ _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and])

end OrdinalSumChain

/-- Order isomorphism between the ordinal sum of chains `OrdinalSumChain n m` and `Fin (n + m)`. -/
def ordinalSumChainOrderIso (n m : ℕ) : OrdinalSumChain n m ≃o Fin (n + m) where
  toFun | .lower i => Fin.castAdd m i | .upper j => Fin.natAdd n j
  invFun := Fin.addCases OrdinalSumChain.lower OrdinalSumChain.upper
  left_inv x := by cases x <;> simp
  right_inv y := by refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) y <;> simp
  map_rel_iff' {x y} := by
    rcases x with i | j <;> rcases y with i' | j'
    · change Fin.castAdd m i ≤ Fin.castAdd m i' ↔ i ≤ i'
      rw [← Fin.val_fin_le, Fin.val_castAdd, Fin.val_castAdd, Fin.val_fin_le]
    · simp only [OrdinalSumChain.lower_le_upper, iff_true]
      exact Fin.val_fin_le.mp (by simp; omega)
    · simp only [OrdinalSumChain.not_upper_le_lower, iff_false]
      exact fun h ↦ absurd (Fin.val_fin_le.mpr h) (by simp; omega)
    · change Fin.natAdd n j ≤ Fin.natAdd n j' ↔ j ≤ j'
      rw [← Fin.val_fin_le, Fin.val_natAdd, Fin.val_natAdd, Nat.add_le_add_iff_left,
        Fin.val_fin_le]

/-! ### 6. Opposite-Sign Pair Counts on Finite Posets -/

/-- The finset of strictly ordered pairs `(x, y)` in `α` with opposite `Bool` labels
`d x ≠ d y`. -/
def posetOppPairs (α : Type*) [Fintype α] [Preorder α] [DecidableLT α]
    (d : α → Bool) : Finset (α × α) :=
  Finset.univ.filter fun p ↦ p.1 < p.2 ∧ d p.1 ≠ d p.2

theorem posetOppPairs_def (α : Type*) [Fintype α] [Preorder α] [DecidableLT α] (d : α → Bool) :
    posetOppPairs α d = Finset.univ.filter fun p ↦ p.1 < p.2 ∧ d p.1 ≠ d p.2 := rfl

@[simp] theorem mem_posetOppPairs {α : Type*} [Fintype α] [Preorder α] [DecidableLT α]
    {d : α → Bool} {p : α × α} :
    p ∈ posetOppPairs α d ↔ p.1 < p.2 ∧ d p.1 ≠ d p.2 := by
  simp [posetOppPairs]

private lemma card_posetOppPairs_eq_sum (α : Type*) [Fintype α] [Preorder α] [DecidableLT α]
    (d : α → Bool) :
    (posetOppPairs α d).card =
      ∑ x : α, ∑ y : α, if x < y ∧ d x ≠ d y then 1 else 0 := by
  rw [posetOppPairs, Finset.card_filter, ← Fintype.sum_prod_type']

private lemma sum_ite_bool_ne_left {α : Type*} [Fintype α] (c : Bool) (f : α → Bool) :
    (∑ a : α, if c ≠ f a then 1 else 0) =
      if c = false then
        Fintype.card α - (Finset.univ.filter fun a : α ↦ f a = false).card
      else (Finset.univ.filter fun a : α ↦ f a = false).card := by
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset α)) (p := fun a ↦ f a = false)
  rw [Finset.card_univ] at hpart
  cases c with
  | false => simp only [↓reduceIte, ne_eq, eq_comm (a := false)]; rw [← Finset.card_filter]; omega
  | true =>
    simp only [Bool.true_eq_false, ↓reduceIte, ne_eq]
    rw [← Finset.card_filter,
      Finset.filter_congr (q := fun a : α ↦ f a = false) (fun a _ ↦ by cases f a <;> decide)]

private lemma sum_ite_bool_ne_prod {α β : Type*} [Fintype α] [Fintype β]
    (f : α → Bool) (g : β → Bool) :
    (∑ a : α, ∑ b : β, if f a ≠ g b then 1 else 0) =
      (Finset.univ.filter fun a : α ↦ f a = false).card *
        (Fintype.card β - (Finset.univ.filter fun b : β ↦ g b = false).card) +
      (Fintype.card α - (Finset.univ.filter fun a : α ↦ f a = false).card) *
        (Finset.univ.filter fun b : β ↦ g b = false).card := by
  simp_rw [sum_ite_bool_ne_left]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset α)) (p := fun a ↦ f a = false)
  rw [Finset.card_univ] at hpart
  congr 1
  rw [show (Finset.univ.filter fun a : α ↦ ¬ f a = false).card =
      Fintype.card α - (Finset.univ.filter fun a : α ↦ f a = false).card by omega]

/-- Order isomorphisms preserve the number of opposite-sign ordered pairs. -/
theorem card_posetOppPairs_orderIso {α β : Type*} [Fintype α] [Preorder α] [DecidableLT α]
    [Fintype β] [Preorder β] [DecidableLT β] (e : α ≃o β) (d : β → Bool) :
    (posetOppPairs α (d ∘ e)).card = (posetOppPairs β d).card := by
  refine Finset.card_bij (fun p _ ↦ (e p.1, e p.2)) ?_ ?_ ?_
  · intro p hp; rw [mem_posetOppPairs] at hp ⊢; exact ⟨e.lt_iff_lt.mpr hp.1, hp.2⟩
  · intro p₁ _ p₂ _ h
    exact Prod.ext (e.injective (Prod.mk.inj h).1) (e.injective (Prod.mk.inj h).2)
  · intro q hq; rw [mem_posetOppPairs] at hq
    refine ⟨(e.symm q.1, e.symm q.2), mem_posetOppPairs.mpr (by simpa [Function.comp] using hq),
      by ext <;> simp⟩

/-- In any finite linear order, the number of strictly ordered pairs with opposite `Bool`
labels equals `j * (card α - j)`, where `j` is the count of `false` labels. -/
theorem card_posetOppPairs_of_linearOrder (α : Type*) [Fintype α] [LinearOrder α]
    (d : α → Bool) :
    (posetOppPairs α d).card =
      (Finset.univ.filter fun x : α ↦ d x = false).card *
        (Fintype.card α - (Finset.univ.filter fun x : α ↦ d x = false).card) := by
  let F := Finset.univ.filter (fun x : α ↦ d x = false)
  let T := Finset.univ.filter (fun x : α ↦ d x = true)
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset α)) (p := fun x ↦ d x = false)
  rw [Finset.card_univ] at hpart
  have hT_eq : T = Finset.univ.filter (fun x : α ↦ ¬ d x = false) :=
    Finset.filter_congr fun x _ ↦ by cases d x <;> decide
  have hT_card : T.card = Fintype.card α - F.card := by
    rw [hT_eq]; change _ = Fintype.card α - (Finset.univ.filter fun x ↦ d x = false).card; omega
  rw [← hT_card, ← Finset.card_product]
  refine Finset.card_bij (fun p _ ↦ if d p.1 = false then (p.1, p.2) else (p.2, p.1)) ?_ ?_ ?_
  · intro p hp; rw [mem_posetOppPairs] at hp
    split_ifs with h1
    · exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by cases h2 : d p.2 <;> simp_all⟩⟩
    · exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by cases h2 : d p.2 <;> simp_all⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_true_of_not_eq_false h1⟩⟩
  · intro p₁ hp₁ p₂ hp₂ h; rw [mem_posetOppPairs] at hp₁ hp₂
    split_ifs at h with h1 h2
    · exact h
    · exfalso; rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2] at hp₁; exact lt_asymm hp₁.1 hp₂.1
    · exfalso; rw [← (Prod.mk.inj h).1, ← (Prod.mk.inj h).2] at hp₂; exact lt_asymm hp₁.1 hp₂.1
    · ext <;> [exact (Prod.mk.inj h).2; exact (Prod.mk.inj h).1]
  · intro q hq; rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hq
    rcases hq with ⟨⟨_, hq1⟩, ⟨_, hq2⟩⟩
    have hne : q.1 ≠ q.2 := fun h ↦ by rw [h] at hq1; rw [hq1] at hq2; contradiction
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨(q.1, q.2), mem_posetOppPairs.mpr ⟨hlt, ?_⟩, by simp [hq1]⟩; rw [hq1, hq2]; decide
    · refine ⟨(q.2, q.1), mem_posetOppPairs.mpr ⟨hgt, ?_⟩, by simp [hq2]⟩; rw [hq1, hq2]; decide

/-- On `Fin n`, the number of strictly ordered pairs with opposite `Bool` labels equals
`j * (n - j)`, where `j` is the count of `false` labels. -/
theorem card_posetOppPairs_fin (n : ℕ) (d : Fin n → Bool) :
    (posetOppPairs (Fin n) d).card =
      (Finset.univ.filter fun i : Fin n ↦ d i = false).card *
        (n - (Finset.univ.filter fun i : Fin n ↦ d i = false).card) := by
  simpa using card_posetOppPairs_of_linearOrder (Fin n) d

private lemma sum_fin_lt_opp {α : Type*} [PartialOrder α] [DecidableLT α] {n : ℕ}
    (f : Fin n → α) (hf : ∀ i j : Fin n, f i < f j ↔ i < j) (d : α → Bool) :
    (∑ i : Fin n, ∑ j : Fin n, if f i < f j ∧ d (f i) ≠ d (f j) then 1 else 0) =
      (Finset.univ.filter fun i : Fin n ↦ d (f i) = false).card *
        (n - (Finset.univ.filter fun i : Fin n ↦ d (f i) = false).card) := by
  simp_rw [hf]
  exact (card_posetOppPairs_eq_sum (Fin n) (fun i ↦ d (f i))).symm.trans
    (card_posetOppPairs_fin n (fun i ↦ d (f i)))

private lemma sum_fin_cross_opp {α : Type*} [PartialOrder α] [DecidableLT α] {n m : ℕ}
    (f : Fin n → α) (g : Fin m → α) (hfg : ∀ i j, f i < g j) (d : α → Bool) :
    (∑ i : Fin n, ∑ j : Fin m, if f i < g j ∧ d (f i) ≠ d (g j) then 1 else 0) =
      (Finset.univ.filter fun i : Fin n ↦ d (f i) = false).card *
        (m - (Finset.univ.filter fun j : Fin m ↦ d (g j) = false).card) +
      (n - (Finset.univ.filter fun i : Fin n ↦ d (f i) = false).card) *
        (Finset.univ.filter fun j : Fin m ↦ d (g j) = false).card := by
  simp only [hfg, true_and]
  simpa using sum_ite_bool_ne_prod (fun i : Fin n ↦ d (f i)) (fun j : Fin m ↦ d (g j))

private lemma sum_const_lt_fin_opp {α : Type*} [PartialOrder α] [DecidableLT α] {n : ℕ}
    (a : α) (f : Fin n → α) (haf : ∀ i, a < f i) (d : α → Bool) :
    (∑ i : Fin n, if a < f i ∧ d a ≠ d (f i) then 1 else 0) =
      if d a = false then n - (Finset.univ.filter fun i : Fin n ↦ d (f i) = false).card
      else (Finset.univ.filter fun i : Fin n ↦ d (f i) = false).card := by
  simp only [haf, true_and]; simpa using sum_ite_bool_ne_left (d a) (fun i : Fin n ↦ d (f i))

private lemma sum_fin_lt_const_opp {α : Type*} [PartialOrder α] [DecidableLT α] {n : ℕ}
    (f : Fin n → α) (b : α) (hfb : ∀ i, f i < b) (d : α → Bool) :
    (∑ i : Fin n, if f i < b ∧ d (f i) ≠ d b then 1 else 0) =
      if d b = false then n - (Finset.univ.filter fun i : Fin n ↦ d (f i) = false).card
      else (Finset.univ.filter fun i : Fin n ↦ d (f i) = false).card := by
  simp only [hfb, true_and]; simp_rw [ne_comm (b := d b)]
  simpa using sum_ite_bool_ne_left (d b) (fun i : Fin n ↦ d (f i))

/-- Opposite-sign pair count decomposition on `StarPoset m`. -/
theorem card_posetOppPairs_starPoset {s : ℕ} (m : Fin s → ℕ) (d : StarPoset m → Bool) :
    (posetOppPairs (StarPoset m) d).card =
      ∑ k : Fin s,
        ((Finset.univ.filter fun i : Fin (m k) ↦ d (.branch k i) = false).card *
          (m k - (Finset.univ.filter fun i : Fin (m k) ↦ d (.branch k i) = false).card) +
        if d .root = false then
          m k - (Finset.univ.filter fun i : Fin (m k) ↦ d (.branch k i) = false).card
        else (Finset.univ.filter fun i : Fin (m k) ↦ d (.branch k i) = false).card) := by
  rw [card_posetOppPairs_eq_sum]
  have hsum (f : StarPoset m → ℕ) : (∑ x : StarPoset m, f x) =
      f .root + ∑ k : Fin s, ∑ i : Fin (m k), f (.branch k i) := by
    rw [Fintype.sum_equiv (StarPoset.equivSum m) f
      (fun y ↦ match y with | Sum.inl _ => f .root | Sum.inr ⟨k, i⟩ => f (.branch k i))
      (fun x ↦ by cases x <;> rfl), Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sigma]
  simp_rw [hsum]
  have hbb (k : Fin s) (i : Fin (m k)) :
      (∑ k' : Fin s, ∑ j : Fin (m k'),
        if (StarPoset.branch k i : StarPoset m) < .branch k' j ∧
          d (.branch k i) ≠ d (.branch k' j) then 1 else 0) =
      ∑ j : Fin (m k), if i < j ∧ d (.branch k i) ≠ d (.branch k j) then 1 else 0 := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'; refine Finset.sum_eq_zero fun j _ ↦ ?_; simp [hk'.symm]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  simp only [StarPoset.not_root_lt_root, StarPoset.not_branch_lt_root, false_and, ↓reduceIte,
    zero_add]
  simp_rw [hbb]
  have hdiag (k : Fin s) :
      (∑ i : Fin (m k), ∑ j : Fin (m k),
        if i < j ∧ d (.branch k i) ≠ d (.branch k j) then 1 else 0) =
      (Finset.univ.filter fun i : Fin (m k) ↦ d (.branch k i) = false).card *
        (m k - (Finset.univ.filter fun i : Fin (m k) ↦ d (.branch k i) = false).card) :=
    (card_posetOppPairs_eq_sum (Fin (m k)) _).symm.trans (card_posetOppPairs_fin _ _)
  simp_rw [hdiag, fun k ↦ sum_const_lt_fin_opp StarPoset.root (StarPoset.branch k)
    (StarPoset.root_lt_branch k) d, ← Finset.sum_add_distrib, add_comm]

/-- Opposite-sign pair count decomposition on `TwoBranchPoset n m`. -/
theorem card_posetOppPairs_twoBranchPoset (n m : ℕ) (d : TwoBranchPoset n m → Bool) :
    (posetOppPairs (TwoBranchPoset n m) d).card =
      ((Finset.univ.filter fun i : Fin n ↦ d (twoBranchLeft i) = false).card *
        (n - (Finset.univ.filter fun i : Fin n ↦ d (twoBranchLeft i) = false).card) +
      if d twoBranchRoot = false then
        n - (Finset.univ.filter fun i : Fin n ↦ d (twoBranchLeft i) = false).card
      else (Finset.univ.filter fun i : Fin n ↦ d (twoBranchLeft i) = false).card) +
      ((Finset.univ.filter fun j : Fin m ↦ d (twoBranchRight j) = false).card *
        (m - (Finset.univ.filter fun j : Fin m ↦ d (twoBranchRight j) = false).card) +
      if d twoBranchRoot = false then
        m - (Finset.univ.filter fun j : Fin m ↦ d (twoBranchRight j) = false).card
      else (Finset.univ.filter fun j : Fin m ↦ d (twoBranchRight j) = false).card) := by
  have h := card_posetOppPairs_starPoset ![n, m] d; rw [Fin.sum_univ_two] at h; exact h

/-- Opposite-sign pair count decomposition on `RhombusPoset n m`. -/
theorem card_posetOppPairs_rhombusPoset (n m : ℕ) (d : RhombusPoset n m → Bool) :
    (posetOppPairs (RhombusPoset n m) d).card =
      (Finset.univ.filter fun i : Fin n ↦ d (.left i) = false).card *
        (n - (Finset.univ.filter fun i : Fin n ↦ d (.left i) = false).card) +
      (Finset.univ.filter fun j : Fin m ↦ d (.right j) = false).card *
        (m - (Finset.univ.filter fun j : Fin m ↦ d (.right j) = false).card) +
      (if d .bot = false then
        (n - (Finset.univ.filter fun i : Fin n ↦ d (.left i) = false).card) +
          (m - (Finset.univ.filter fun j : Fin m ↦ d (.right j) = false).card)
      else (Finset.univ.filter fun i : Fin n ↦ d (.left i) = false).card +
          (Finset.univ.filter fun j : Fin m ↦ d (.right j) = false).card) +
      (if d .top = false then
        (n - (Finset.univ.filter fun i : Fin n ↦ d (.left i) = false).card) +
          (m - (Finset.univ.filter fun j : Fin m ↦ d (.right j) = false).card)
      else (Finset.univ.filter fun i : Fin n ↦ d (.left i) = false).card +
          (Finset.univ.filter fun j : Fin m ↦ d (.right j) = false).card) +
      (if d .bot ≠ d .top then 1 else 0) := by
  rw [card_posetOppPairs_eq_sum]
  have hsum (f : RhombusPoset n m → ℕ) : (∑ x : RhombusPoset n m, f x) =
      f .bot + f .top + (∑ i : Fin n, f (.left i)) + ∑ j : Fin m, f (.right j) := by
    rw [Fintype.sum_equiv (RhombusPoset.equivSum n m) f (fun y ↦ match y with
      | Sum.inl (Sum.inl _) => f .bot | Sum.inl (Sum.inr _) => f .top
      | Sum.inr (Sum.inl i) => f (.left i) | Sum.inr (Sum.inr j) => f (.right j))
      (fun x ↦ by cases x <;> rfl)]
    simp [Fintype.sum_sum_type]; ring
  simp_rw [hsum]
  simp only [lt_self_iff_false, false_and, ↓reduceIte, RhombusPoset.not_left_lt_bot,
    RhombusPoset.not_right_lt_bot, RhombusPoset.not_top_lt_bot, RhombusPoset.not_top_lt_left,
    RhombusPoset.not_top_lt_right, RhombusPoset.not_left_lt_right,
    RhombusPoset.not_right_lt_left, Finset.sum_const_zero, RhombusPoset.bot_lt_top, true_and,
    add_zero, zero_add]
  simp_rw [Finset.sum_add_distrib]
  rw [sum_fin_lt_opp RhombusPoset.left RhombusPoset.left_lt_left_iff d,
    sum_fin_lt_opp RhombusPoset.right RhombusPoset.right_lt_right_iff d,
    sum_const_lt_fin_opp RhombusPoset.bot RhombusPoset.left RhombusPoset.bot_lt_left d,
    sum_const_lt_fin_opp RhombusPoset.bot RhombusPoset.right RhombusPoset.bot_lt_right d,
    sum_fin_lt_const_opp RhombusPoset.left RhombusPoset.top RhombusPoset.left_lt_top d,
    sum_fin_lt_const_opp RhombusPoset.right RhombusPoset.top RhombusPoset.right_lt_top d]
  cases d .bot <;> cases d .top <;> simp <;> ring

/-- Opposite-sign pair count decomposition on `YPoset n m l`. -/
theorem card_posetOppPairs_yPoset (n m l : ℕ) (d : YPoset n m l → Bool) :
    (posetOppPairs (YPoset n m l) d).card =
      (Finset.univ.filter fun i : Fin n ↦ d (.stem i) = false).card *
        (n - (Finset.univ.filter fun i : Fin n ↦ d (.stem i) = false).card) +
      (Finset.univ.filter fun j : Fin m ↦ d (.leftBranch j) = false).card *
        (m - (Finset.univ.filter fun j : Fin m ↦ d (.leftBranch j) = false).card) +
      (Finset.univ.filter fun k : Fin l ↦ d (.rightBranch k) = false).card *
        (l - (Finset.univ.filter fun k : Fin l ↦ d (.rightBranch k) = false).card) +
      ((Finset.univ.filter fun i : Fin n ↦ d (.stem i) = false).card *
        (m - (Finset.univ.filter fun j : Fin m ↦ d (.leftBranch j) = false).card) +
      (n - (Finset.univ.filter fun i : Fin n ↦ d (.stem i) = false).card) *
        (Finset.univ.filter fun j : Fin m ↦ d (.leftBranch j) = false).card) +
      ((Finset.univ.filter fun i : Fin n ↦ d (.stem i) = false).card *
        (l - (Finset.univ.filter fun k : Fin l ↦ d (.rightBranch k) = false).card) +
      (n - (Finset.univ.filter fun i : Fin n ↦ d (.stem i) = false).card) *
        (Finset.univ.filter fun k : Fin l ↦ d (.rightBranch k) = false).card) := by
  rw [card_posetOppPairs_eq_sum]
  have hsum (f : YPoset n m l → ℕ) : (∑ x : YPoset n m l, f x) =
      (∑ i : Fin n, f (.stem i)) + (∑ j : Fin m, f (.leftBranch j)) +
        ∑ k : Fin l, f (.rightBranch k) := by
    rw [Fintype.sum_equiv (YPoset.equivSum n m l) f (fun y ↦ match y with
      | Sum.inl i => f (.stem i) | Sum.inr (Sum.inl j) => f (.leftBranch j)
      | Sum.inr (Sum.inr k) => f (.rightBranch k)) (fun x ↦ by cases x <;> rfl)]
    simp [Fintype.sum_sum_type, add_assoc]
  simp_rw [hsum]
  simp only [YPoset.not_leftBranch_lt_stem, YPoset.not_rightBranch_lt_stem,
    YPoset.not_leftBranch_lt_rightBranch, YPoset.not_rightBranch_lt_leftBranch, false_and,
    ↓reduceIte, Finset.sum_const_zero, add_zero, zero_add]
  simp_rw [Finset.sum_add_distrib]
  rw [sum_fin_lt_opp YPoset.stem YPoset.stem_lt_stem_iff d,
    sum_fin_lt_opp YPoset.leftBranch YPoset.leftBranch_lt_leftBranch_iff d,
    sum_fin_lt_opp YPoset.rightBranch YPoset.rightBranch_lt_rightBranch_iff d,
    sum_fin_cross_opp YPoset.stem YPoset.leftBranch YPoset.stem_lt_leftBranch d,
    sum_fin_cross_opp YPoset.stem YPoset.rightBranch YPoset.stem_lt_rightBranch d]
  ring

/-- Opposite-sign pair count formula on `Bipartite22Poset`. -/
theorem card_posetOppPairs_bipartite22Poset (d : Bipartite22Poset → Bool) :
    (posetOppPairs Bipartite22Poset d).card =
      (if d .x1 ≠ d .x3 then 1 else 0) + (if d .x1 ≠ d .x4 then 1 else 0) +
      (if d .x2 ≠ d .x3 then 1 else 0) + (if d .x2 ≠ d .x4 then 1 else 0) := by
  rw [card_posetOppPairs_eq_sum]
  have hsum (f : Bipartite22Poset → ℕ) :
      (∑ x : Bipartite22Poset, f x) = f .x1 + f .x2 + f .x3 + f .x4 := by
    rw [Fintype.sum_equiv Bipartite22Poset.equivFin4 f (fun i ↦ match i with
      | ⟨0, _⟩ => f .x1 | ⟨1, _⟩ => f .x2 | ⟨2, _⟩ => f .x3 | ⟨3, _⟩ => f .x4)
      (fun x ↦ by cases x <;> rfl)]
    simp [Fin.sum_univ_four, add_assoc]
  simp_rw [hsum]
  have hlt : ∀ x y : Bipartite22Poset, (x < y) ↔ (x = .x1 ∧ y = .x3) ∨ (x = .x1 ∧ y = .x4) ∨
      (x = .x2 ∧ y = .x3) ∨ (x = .x2 ∧ y = .x4) := by intro x y; cases x <;> cases y <;> decide
  simp [hlt, add_assoc]

/-- Opposite-sign pair count decomposition on `OrdinalSumChain n m`. -/
theorem card_posetOppPairs_ordinalSumChain (n m : ℕ) (d : OrdinalSumChain n m → Bool) :
    (posetOppPairs (OrdinalSumChain n m) d).card =
      (Finset.univ.filter fun i : Fin n ↦ d (.lower i) = false).card *
        (n - (Finset.univ.filter fun i : Fin n ↦ d (.lower i) = false).card) +
      (Finset.univ.filter fun j : Fin m ↦ d (.upper j) = false).card *
        (m - (Finset.univ.filter fun j : Fin m ↦ d (.upper j) = false).card) +
      ((Finset.univ.filter fun i : Fin n ↦ d (.lower i) = false).card *
        (m - (Finset.univ.filter fun j : Fin m ↦ d (.upper j) = false).card) +
      (n - (Finset.univ.filter fun i : Fin n ↦ d (.lower i) = false).card) *
        (Finset.univ.filter fun j : Fin m ↦ d (.upper j) = false).card) := by
  rw [card_posetOppPairs_eq_sum]
  have hsum (f : OrdinalSumChain n m → ℕ) : (∑ x : OrdinalSumChain n m, f x) =
      (∑ i : Fin n, f (.lower i)) + ∑ j : Fin m, f (.upper j) := by
    rw [Fintype.sum_equiv (OrdinalSumChain.equivSum n m) f
      (fun y ↦ match y with | Sum.inl i => f (.lower i) | Sum.inr j => f (.upper j))
      (fun x ↦ by cases x <;> rfl)]
    exact Fintype.sum_sum_type _
  simp_rw [hsum]
  simp only [OrdinalSumChain.not_upper_lt_lower, false_and, ↓reduceIte,
    Finset.sum_const_zero, zero_add]
  simp_rw [Finset.sum_add_distrib]
  rw [sum_fin_lt_opp OrdinalSumChain.lower OrdinalSumChain.lower_lt_lower_iff d,
    sum_fin_lt_opp OrdinalSumChain.upper OrdinalSumChain.upper_lt_upper_iff d,
    sum_fin_cross_opp OrdinalSumChain.lower OrdinalSumChain.upper OrdinalSumChain.lower_lt_upper d]
  ring

/-! ### 7. Binomial and Parity-Binomial Grouping Helpers -/

/-- Canonical equivalence between `Fin n → Bool` and `Finset (Fin n)` sending a `Bool`
assignment to its subset of `false` coordinates. -/
def finBoolEquivFinset (n : ℕ) : (Fin n → Bool) ≃ Finset (Fin n) where
  toFun d := Finset.univ.filter fun i ↦ d i = false
  invFun s i := !(decide (i ∈ s))
  left_inv d := by ext i; by_cases h : d i = false <;> simp [h]
  right_inv s := by ext i; by_cases h : i ∈ s <;> simp [h]

/-- Grouping a sum over `d : Fin n → Bool` by the number `j` of `false` coordinates yields a
binomial sum over `j ∈ Finset.range (n + 1)`. -/
theorem sum_fin_bool_eq_sum_choose (n : ℕ) {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    (∑ d : Fin n → Bool, f (Finset.univ.filter fun i : Fin n ↦ d i = false).card) =
      ∑ j ∈ Finset.range (n + 1), Nat.choose n j • f j := by
  rw [Fintype.sum_equiv (finBoolEquivFinset n)
    (fun d ↦ f (Finset.univ.filter fun i : Fin n ↦ d i = false).card)
    (fun s ↦ f s.card) (fun _ ↦ rfl)]
  change (∑ s ∈ (Finset.univ : Finset (Finset (Fin n))), f s.card) = _
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (n + 1))
    (g := Finset.card)
    (fun s _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using s.card_le_univ)))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hconst : (∑ _s ∈ Finset.univ.filter (fun s : Finset (Fin n) ↦ s.card = j), f j) =
      Nat.choose n j • f j := by
    rw [Finset.sum_const]; congr 1
    rw [show Finset.univ.filter (fun s : Finset (Fin n) ↦ s.card = j) =
        (Finset.univ : Finset (Fin n)).powersetCard j by ext s; simp,
      Finset.card_powersetCard, Finset.card_fin]
  exact (Finset.sum_congr rfl fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2]).trans hconst

/-- Multiplicative `Semiring` version of `sum_fin_bool_eq_sum_choose`. -/
theorem sum_fin_bool_mul_eq_sum_choose (n : ℕ) {R : Type*} [Semiring R] (f : ℕ → R) :
    (∑ d : Fin n → Bool, f (Finset.univ.filter fun i : Fin n ↦ d i = false).card) =
      ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : R) * f j := by
  rw [sum_fin_bool_eq_sum_choose]; simp [nsmul_eq_mul]

/-- Parity-binomial grouping identity for weighted binomial sums: pairs symmetric indices
`j = (n - p) / 2` and `n - j = (n + p) / 2` indexed by `1 ≤ p ≤ n` with `2 ∣ n - p`, plus
the central term `j = n / 2` when `2 ∣ n`. -/
theorem sum_range_choose_eq_parity (n : ℕ) {M : Type*} [AddCommMonoid M] (g : ℕ → M) :
    (∑ j ∈ Finset.range (n + 1), Nat.choose n j • g j) =
      (∑ p ∈ (Finset.Icc 1 n).filter (fun p ↦ 2 ∣ n - p),
        Nat.choose n ((n - p) / 2) • (g ((n - p) / 2) + g ((n + p) / 2))) +
      if 2 ∣ n then Nat.choose n (n / 2) • g (n / 2) else 0 := by
  let S₁ := (Finset.range (n + 1)).filter (fun j ↦ 2 * j < n)
  let S₂ := (Finset.range (n + 1)).filter (fun j ↦ n < 2 * j)
  let S₀ := (Finset.range (n + 1)).filter (fun j ↦ 2 * j = n)
  have h12 : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun j _ hlt hgt ↦ by omega
  have h120 : Disjoint (S₁ ∪ S₂) S₀ := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_filter.mpr fun j _ hlt heq ↦ by omega,
     Finset.disjoint_filter.mpr fun j _ hgt heq ↦ by omega⟩
  have hunion : S₁ ∪ S₂ ∪ S₀ = Finset.range (n + 1) := by
    ext j; simp only [S₁, S₂, S₀, Finset.mem_union, Finset.mem_filter, Finset.mem_range]; omega
  have hS₂ : (∑ j ∈ S₂, Nat.choose n j • g j) = ∑ j ∈ S₁, Nat.choose n j • g (n - j) := by
    refine Finset.sum_bij (fun j _ ↦ n - j) ?_ ?_ ?_ ?_
    · intro j hj; simp only [S₂, Finset.mem_filter, Finset.mem_range] at hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
    · intro j₁ hj₁ j₂ hj₂ h; simp only [S₂, Finset.mem_filter, Finset.mem_range] at hj₁ hj₂; omega
    · intro j hj; simp only [S₁, Finset.mem_filter, Finset.mem_range] at hj
      exact ⟨n - j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
    · intro j hj; simp only [S₂, Finset.mem_filter, Finset.mem_range] at hj
      rw [← Nat.choose_symm (by omega : j ≤ n), Nat.sub_sub_self (by omega : j ≤ n)]
  have hS₀ : (∑ j ∈ S₀, Nat.choose n j • g j) =
      if 2 ∣ n then Nat.choose n (n / 2) • g (n / 2) else 0 := by
    split_ifs with hdvd
    · rw [show S₀ = {n / 2} by ext j; simp [S₀]; omega, Finset.sum_singleton]
    · have hempty : S₀ = ∅ := by
        ext j; simp only [S₀, Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
        rintro ⟨_, heq⟩; exact hdvd ⟨j, by omega⟩
      rw [hempty, Finset.sum_empty]
  have hS₁ : (∑ j ∈ S₁, Nat.choose n j • (g j + g (n - j))) =
      ∑ p ∈ (Finset.Icc 1 n).filter (fun p ↦ 2 ∣ n - p),
        Nat.choose n ((n - p) / 2) • (g ((n - p) / 2) + g ((n + p) / 2)) := by
    refine Finset.sum_bij (fun j _ ↦ n - 2 * j) ?_ ?_ ?_ ?_
    · intro j hj; simp only [S₁, Finset.mem_filter, Finset.mem_range] at hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨j, by omega⟩⟩
    · intro j₁ hj₁ j₂ hj₂ h; simp only [S₁, Finset.mem_filter, Finset.mem_range] at hj₁ hj₂; omega
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_Icc] at hp
      rcases hp with ⟨⟨hp1, hpn⟩, ⟨j, hj⟩⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
    · intro j hj; simp only [S₁, Finset.mem_filter, Finset.mem_range] at hj
      rw [show (n - (n - 2 * j)) / 2 = j by omega, show (n + (n - 2 * j)) / 2 = n - j by omega]
  rw [← hunion, Finset.sum_union h120, Finset.sum_union h12, hS₂, hS₀, ← Finset.sum_add_distrib]
  simp_rw [← nsmul_add]; rw [hS₁]

/-- Multiplicative `Semiring` version of `sum_range_choose_eq_parity`. -/
theorem sum_range_choose_mul_eq_parity (n : ℕ) {R : Type*} [Semiring R] (g : ℕ → R) :
    (∑ j ∈ Finset.range (n + 1), (Nat.choose n j : R) * g j) =
      (∑ p ∈ (Finset.Icc 1 n).filter (fun p ↦ 2 ∣ n - p),
        (Nat.choose n ((n - p) / 2) : R) * (g ((n - p) / 2) + g ((n + p) / 2))) +
      if 2 ∣ n then (Nat.choose n (n / 2) : R) * g (n / 2) else 0 := by
  simpa [nsmul_eq_mul] using sum_range_choose_eq_parity n g

/-- Combined binomial and parity grouping for sums over `d : Fin n → Bool`. -/
theorem sum_fin_bool_eq_parity (n : ℕ) {M : Type*} [AddCommMonoid M] (g : ℕ → M) :
    (∑ d : Fin n → Bool, g (Finset.univ.filter fun i : Fin n ↦ d i = false).card) =
      (∑ p ∈ (Finset.Icc 1 n).filter (fun p ↦ 2 ∣ n - p),
        Nat.choose n ((n - p) / 2) • (g ((n - p) / 2) + g ((n + p) / 2))) +
      if 2 ∣ n then Nat.choose n (n / 2) • g (n / 2) else 0 := by
  rw [sum_fin_bool_eq_sum_choose, sum_range_choose_eq_parity]

/-- Multiplicative `Semiring` version of `sum_fin_bool_eq_parity`. -/
theorem sum_fin_bool_mul_eq_parity (n : ℕ) {R : Type*} [Semiring R] (g : ℕ → R) :
    (∑ d : Fin n → Bool, g (Finset.univ.filter fun i : Fin n ↦ d i = false).card) =
      (∑ p ∈ (Finset.Icc 1 n).filter (fun p ↦ 2 ∣ n - p),
        (Nat.choose n ((n - p) / 2) : R) * (g ((n - p) / 2) + g ((n + p) / 2))) +
      if 2 ∣ n then (Nat.choose n (n / 2) : R) * g (n / 2) else 0 := by
  rw [sum_fin_bool_mul_eq_sum_choose, sum_range_choose_mul_eq_parity]

/-- Quadratic exponent identity `((n - p) / 2) * ((n + p) / 2) = (n ^ 2 - p ^ 2) / 4` when
`p ≤ n` and `2 ∣ n - p`. -/
theorem mul_sub_eq_sq_sub_sq_div_four {n p : ℕ} (hp : p ≤ n) (hdvd : 2 ∣ n - p) :
    ((n - p) / 2) * ((n + p) / 2) = (n ^ 2 - p ^ 2) / 4 := by
  rcases hdvd with ⟨j, hj⟩
  have hn : n = 2 * j + p := by omega
  have hle : p ^ 2 ≤ (2 * j + p) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hsq : n ^ 2 - p ^ 2 = 4 * (j * (j + p)) := by rw [hn]; zify [hle]; ring
  rw [show (n - p) / 2 = j by omega, show (n + p) / 2 = j + p by omega, hsq,
    Nat.mul_div_right _ (by decide)]

/-- Central quadratic exponent identity `(n / 2) * (n - n / 2) = n ^ 2 / 4` when `2 ∣ n`. -/
theorem half_mul_sub_half {n : ℕ} (hdvd : 2 ∣ n) : (n / 2) * (n - n / 2) = n ^ 2 / 4 := by
  rcases hdvd with ⟨k, rfl⟩
  rw [show (2 * k) / 2 = k by omega, show 2 * k - k = k by omega,
    show (2 * k) ^ 2 = 4 * (k * k) by ring, Nat.mul_div_right _ (by decide)]

/-- Cross-block opposite-sign count identity `((n - a) / 2) * ((m + b) / 2) +
((n + a) / 2) * ((m - b) / 2) = (n * m - a * b) / 2`. -/
theorem cross_opp_eq_mul_sub_div_two {n m a b : ℕ} (ha : a ≤ n) (hb : b ≤ m)
    (hda : 2 ∣ n - a) (hdb : 2 ∣ m - b) :
    ((n - a) / 2) * ((m + b) / 2) + ((n + a) / 2) * ((m - b) / 2) = (n * m - a * b) / 2 := by
  rcases hda with ⟨j, hj⟩; rcases hdb with ⟨k, hk⟩
  have hn : n = 2 * j + a := by omega
  have hm : m = 2 * k + b := by omega
  have hab : a * b ≤ (2 * j + a) * (2 * k + b) := Nat.mul_le_mul (by omega) (by omega)
  have hprod : n * m - a * b = 2 * (j * (k + b) + (j + a) * k) := by
    rw [hn, hm]; zify [hab]; ring
  rw [show (n - a) / 2 = j by omega, show (n + a) / 2 = j + a by omega,
    show (m - b) / 2 = k by omega, show (m + b) / 2 = k + b by omega, hprod,
    Nat.mul_div_right _ (by decide)]

/-- Cross-block same-sign count identity `((n - a) / 2) * ((m - b) / 2) +
((n + a) / 2) * ((m + b) / 2) = (n * m + a * b) / 2`. -/
theorem cross_same_eq_mul_add_div_two {n m a b : ℕ} (ha : a ≤ n) (hb : b ≤ m)
    (hda : 2 ∣ n - a) (hdb : 2 ∣ m - b) :
    ((n - a) / 2) * ((m - b) / 2) + ((n + a) / 2) * ((m + b) / 2) = (n * m + a * b) / 2 := by
  rcases hda with ⟨j, hj⟩; rcases hdb with ⟨k, hk⟩
  have hn : n = 2 * j + a := by omega
  have hm : m = 2 * k + b := by omega
  have hprod : n * m + a * b = 2 * (j * k + (j + a) * (k + b)) := by rw [hn, hm]; ring
  rw [show (n - a) / 2 = j by omega, show (n + a) / 2 = j + a by omega,
    show (m - b) / 2 = k by omega, show (m + b) / 2 = k + b by omega, hprod,
    Nat.mul_div_right _ (by decide)]

/-- Cross-block opposite-sign count identity with an even left chain. -/
theorem cross_half_left_opp_eq_mul_div_two {n m b : ℕ} (hb : b ≤ m)
    (hdn : 2 ∣ n) (hdb : 2 ∣ m - b) :
    (n / 2) * ((m + b) / 2) + (n - n / 2) * ((m - b) / 2) = (n * m) / 2 := by
  rcases hdn with ⟨j, rfl⟩; rcases hdb with ⟨k, hk⟩
  have hm : m = 2 * k + b := by omega
  have hprod : (2 * j) * m = 2 * (j * (k + b) + j * k) := by rw [hm]; ring
  rw [show (2 * j) / 2 = j by omega, show 2 * j - j = j by omega,
    show (m + b) / 2 = k + b by omega, show (m - b) / 2 = k by omega, hprod,
    Nat.mul_div_right _ (by decide)]

/-- Cross-block opposite-sign count identity with an even right chain. -/
theorem cross_half_right_opp_eq_mul_div_two {n m a : ℕ} (ha : a ≤ n)
    (hda : 2 ∣ n - a) (hdm : 2 ∣ m) :
    ((n - a) / 2) * (m - m / 2) + ((n + a) / 2) * (m / 2) = (n * m) / 2 := by
  rcases hda with ⟨j, hj⟩; rcases hdm with ⟨k, rfl⟩
  have hn : n = 2 * j + a := by omega
  have hprod : n * (2 * k) = 2 * (j * k + (j + a) * k) := by rw [hn]; ring
  rw [show (n - a) / 2 = j by omega, show (n + a) / 2 = j + a by omega,
    show 2 * k - (2 * k) / 2 = k by omega, show (2 * k) / 2 = k by omega, hprod,
    Nat.mul_div_right _ (by decide)]

/-- Cross-block opposite-sign count identity when both chains have even length. -/
theorem cross_half_both_opp_eq_mul_div_two {n m : ℕ} (hdn : 2 ∣ n) (hdm : 2 ∣ m) :
    (n / 2) * (m - m / 2) + (n - n / 2) * (m / 2) = (n * m) / 2 := by
  rcases hdn with ⟨j, rfl⟩; rcases hdm with ⟨k, rfl⟩
  have hprod : (2 * j) * (2 * k) = 2 * (j * k + j * k) := by ring
  rw [show (2 * j) / 2 = j by omega, show 2 * j - j = j by omega,
    show 2 * k - (2 * k) / 2 = k by omega, show (2 * k) / 2 = k by omega, hprod,
    Nat.mul_div_right _ (by decide)]

/-- Star-branch polynomial factor identity: for any root sign `b : Bool` and branch length `m`,
the branch generating sum equals the parity-grouped star-branch polynomial `P(m)`. -/
theorem sum_starBranch_pow_eq (m : ℕ) (b : Bool) {R : Type*} [CommSemiring R] (q : R) :
    (∑ d : Fin m → Bool,
      q ^ ((Finset.univ.filter fun i : Fin m ↦ d i = false).card *
        (m - (Finset.univ.filter fun i : Fin m ↦ d i = false).card) +
        if b = false then
          m - (Finset.univ.filter fun i : Fin m ↦ d i = false).card
        else
          (Finset.univ.filter fun i : Fin m ↦ d i = false).card)) =
      (∑ p ∈ (Finset.Icc 1 m).filter (fun p ↦ 2 ∣ m - p),
        (Nat.choose m ((m - p) / 2) : R) *
          q ^ ((m ^ 2 - p ^ 2) / 4) * (q ^ ((m + p) / 2) + q ^ ((m - p) / 2))) +
      if 2 ∣ m then (Nat.choose m (m / 2) : R) * q ^ (m ^ 2 / 4) * q ^ (m / 2) else 0 := by
  rw [sum_fin_bool_mul_eq_parity m (fun j ↦ q ^ (j * (m - j) + if b = false then m - j else j))]
  congr 1
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨_, hpm⟩, hdvd⟩
    have hsub : m - (m - p) / 2 = (m + p) / 2 := by omega
    have hsub' : m - (m + p) / 2 = (m - p) / 2 := by omega
    have hquad1 : ((m - p) / 2) * ((m + p) / 2) = (m ^ 2 - p ^ 2) / 4 :=
      mul_sub_eq_sq_sub_sq_div_four hpm hdvd
    have hquad2 : ((m + p) / 2) * ((m - p) / 2) = (m ^ 2 - p ^ 2) / 4 := by
      rw [mul_comm]; exact hquad1
    cases b
    · simp only [↓reduceIte, hsub, hsub', hquad1, hquad2, pow_add]; ring
    · simp only [Bool.true_eq_false, ↓reduceIte, hsub, hsub', hquad1, hquad2, pow_add]; ring
  · by_cases hdvd : 2 ∣ m
    · simp only [hdvd, ↓reduceIte]
      have hsub : m - m / 2 = m / 2 := by omega
      have hquad : (m / 2) * (m / 2) = m ^ 2 / 4 := by
        simpa [hsub] using half_mul_sub_half hdvd
      cases b
      · simp only [↓reduceIte, hsub, hquad, pow_add, mul_assoc]
      · simp only [Bool.true_eq_false, ↓reduceIte, hsub, hquad, pow_add, mul_assoc]
    · simp [hdvd]

end Papers.arxiv_1907_06805

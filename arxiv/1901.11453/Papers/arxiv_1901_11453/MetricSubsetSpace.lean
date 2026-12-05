module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jörg P. Bachmann, "The SuperM-Tree:
   Indexing metric spaces with sized objects", arXiv:1901.11453,
   https://arxiv.org/abs/1901.11453. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Tactic.Linarith

/-!
# Metric Subset Spaces and Duality

This module formalizes Section 2 (Definitions 1 and 2, and Corollary 3 / `cor:reverse`) of
Jörg P. Bachmann, *"The SuperM-Tree: Indexing metric spaces with sized objects"*
(`arXiv:1901.11453`, `main.tex:216-259`).

## Main definitions

* `Papers.arxiv_1901_11453.TotalPreorder`: Total preorder on a type `α` (Definition 1,
  `main.tex:226-233`), together with its induced equivalence relation `TotalPreorder.equiv`
  (`main.tex:235-238`), pullback along an order-valued size map `TotalPreorder.ofMap`, and dual
  `TotalPreorder.reverse`.
* `Papers.arxiv_1901_11453.PseudoMetricSubsetSpace`: Relaxed metric subset space replacing the
  separation axiom `S₂` (`d(x, y) = 0 ↔ x = y`) with reflexivity `d(x, x) = 0`, which is the sharp
  system satisfied by all three concrete subsequence/subset examples (`d₂`, `SDK`, `SHD`) and
  sufficient for duality, SuperM-Tree pruning, and query/insertion correctness.
* `Papers.arxiv_1901_11453.MetricSubsetSpace`: Literal metric subset space (Definition 2,
  `main.tex:242-249`) extending `PseudoMetricSubsetSpace` with `d(x, y) = 0 → x = y`.

## Main results

* `Papers.arxiv_1901_11453.TotalPreorder.equiv_equivalence`: The relation `x ⊑ y ∧ y ⊑ x` is an
  equivalence relation (`main.tex:235-238`).
* `Papers.arxiv_1901_11453.metricSubsetSpaceOfMetricSpace`: Every metric space paired with any
  total preorder forms a literal `MetricSubsetSpace` (`main.tex:251`).
* `Papers.arxiv_1901_11453.PseudoMetricSubsetSpace.reverse` and
  `Papers.arxiv_1901_11453.MetricSubsetSpace.reverse`: Reversing both the total preorder and the
  distance arguments yields a metric subset space (Corollary 3 / `cor:reverse`, `main.tex:255-259`).
* `Papers.arxiv_1901_11453.exists_asymmetric_metricSubsetSpace`: Non-vacuity witness showing
  that literal `MetricSubsetSpace` admits genuinely asymmetric examples.
-/

public section

namespace Papers.arxiv_1901_11453

/-- A total preorder on a type `α` (Definition 1, `main.tex:226-233`): a reflexive, total,
transitive binary relation `le` (`⊑`). -/
@[ext]
structure TotalPreorder (α : Type*) where
  /-- The preorder relation `x ⊑ y`. -/
  le : α → α → Prop
  /-- Reflexivity: `x ⊑ x` for all `x`. -/
  le_refl : ∀ x, le x x
  /-- Totality: `x ⊑ y ∨ y ⊑ x` for all `x, y`. -/
  le_total : ∀ x y, le x y ∨ le y x
  /-- Transitivity: `x ⊑ y → y ⊑ z → x ⊑ z`. -/
  le_trans : ∀ {x y z}, le x y → le y z → le x z

namespace TotalPreorder

variable {α β : Type*}

/-- The equivalence relation induced by a total preorder (`main.tex:235-238`):
`x ≡ y ↔ x ⊑ y ∧ y ⊑ x`. -/
def equiv (P : TotalPreorder α) (x y : α) : Prop :=
  P.le x y ∧ P.le y x

/-- Characterization of `TotalPreorder.equiv`. -/
theorem equiv_iff (P : TotalPreorder α) {x y : α} :
    P.equiv x y ↔ P.le x y ∧ P.le y x :=
  Iff.rfl

/-- The relation `P.equiv` is an equivalence relation (`main.tex:235-238`). -/
theorem equiv_equivalence (P : TotalPreorder α) : Equivalence P.equiv where
  refl x := ⟨P.le_refl x, P.le_refl x⟩
  symm h := ⟨h.2, h.1⟩
  trans h₁ h₂ := ⟨P.le_trans h₁.1 h₂.1, P.le_trans h₂.2 h₁.2⟩

/-- If `¬ (x ⊑ y)`, then `y ⊑ x` by totality. -/
theorem le_of_not_le (P : TotalPreorder α) {x y : α} (h : ¬ P.le x y) : P.le y x :=
  (P.le_total x y).resolve_left h

/-- Strict order induced by a total preorder: `x ⊑ y ∧ ¬ (y ⊑ x)`. -/
def lt (P : TotalPreorder α) (x y : α) : Prop :=
  P.le x y ∧ ¬ P.le y x

/-- `x ⊏ y` is equivalent to `¬ (y ⊑ x)` in a total preorder. -/
theorem lt_iff_not_le (P : TotalPreorder α) {x y : α} :
    P.lt x y ↔ ¬ P.le y x :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨P.le_of_not_le h, h⟩⟩

/-- Transitivity of `le` with `lt` on the right. -/
theorem lt_of_le_of_lt (P : TotalPreorder α) {x y z : α}
    (hxy : P.le x y) (hyz : P.lt y z) : P.lt x z :=
  ⟨P.le_trans hxy hyz.1, fun hzx ↦ hyz.2 (P.le_trans hzx hxy)⟩

/-- Transitivity of `lt` with `le` on the right. -/
theorem lt_of_lt_of_le (P : TotalPreorder α) {x y z : α}
    (hxy : P.lt x y) (hyz : P.le y z) : P.lt x z :=
  ⟨P.le_trans hxy.1 hyz, fun hzx ↦ hxy.2 (P.le_trans hyz hzx)⟩

/-- Total preorder pulled back along a map `f : α → β` into a linearly ordered type `β`
(e.g., sequence length or set cardinality, `main.tex:240`). -/
def ofMap [LinearOrder β] (f : α → β) : TotalPreorder α where
  le x y := f x ≤ f y
  le_refl _ := le_rfl
  le_total x y := _root_.le_total (f x) (f y)
  le_trans h₁ h₂ := _root_.le_trans h₁ h₂

@[simp]
theorem ofMap_le [LinearOrder β] (f : α → β) (x y : α) :
    (ofMap f).le x y ↔ f x ≤ f y := by
  rfl

/-- Total preorder induced by any Mathlib `Preorder` with `Std.Total (· ≤ ·)`. -/
def ofPreorder [Preorder α] [Std.Total (· ≤ · : α → α → Prop)] : TotalPreorder α where
  le x y := x ≤ y
  le_refl := _root_.le_refl
  le_total := Std.Total.total
  le_trans := _root_.le_trans

@[simp]
theorem ofPreorder_le [Preorder α] [Std.Total (· ≤ · : α → α → Prop)] (x y : α) :
    (ofPreorder (α := α)).le x y ↔ x ≤ y := by
  rfl

/-- The dual (reversed) total preorder `y ⊒ x ↔ x ⊑ y` (`cor:reverse`, `main.tex:257`). -/
def reverse (P : TotalPreorder α) : TotalPreorder α where
  le x y := P.le y x
  le_refl := P.le_refl
  le_total x y := P.le_total y x
  le_trans h₁ h₂ := P.le_trans h₂ h₁

@[simp]
theorem reverse_le (P : TotalPreorder α) (x y : α) :
    P.reverse.le x y ↔ P.le y x := by
  rfl

/-- Reversing a total preorder twice recovers the original preorder. -/
@[simp]
theorem reverse_reverse (P : TotalPreorder α) : P.reverse.reverse = P := by
  ext x y
  rfl

end TotalPreorder

/-- A pseudo-metric subset space `(M, ⊑, d)` consisting of a total preorder `⊑` and a
nonnegative distance function `d : M × M → ℝ` satisfying the relaxed transitive-chain triangle
inequality (`S₁`, `main.tex:245-246`) and reflexivity `d(x, x) = 0`.

This is the sharp relaxation of Definition 2 (`main.tex:242-249`) satisfied by all three examples
in Section 2 (`d₂`, `SDK`, `SHD`) and sufficient for Corollary 3, Lemmas 7 and 8, and all
SuperM-Tree query and insertion invariants. -/
@[ext]
structure PseudoMetricSubsetSpace (α : Type*) where
  /-- The size total preorder `⊑`. -/
  preorder : TotalPreorder α
  /-- The asymmetric subset distance function `d : α → α → ℝ`. -/
  dist : α → α → ℝ
  /-- Nonnegativity of distance (`d : M × M → ℝ≥0`, `main.tex:243`). -/
  dist_nonneg : ∀ x y, 0 ≤ dist x y
  /-- Reflexivity: `d(x, x) = 0`. -/
  dist_self : ∀ x, dist x x = 0
  /-- Axiom `S₁`: transitive-chain triangle inequality (`main.tex:245-246`). -/
  dist_triangle : ∀ {x y z}, preorder.le x y → preorder.le y z →
    dist x z ≤ dist x y + dist y z

/-- A literal metric subset space `(M, ⊑, d)` (Definition 2, `main.tex:242-249`), extending
`PseudoMetricSubsetSpace` with the identity-of-indiscernibles half of axiom `S₂`
(`d(x, y) = 0 ↔ x = y`). -/
@[ext]
structure MetricSubsetSpace (α : Type*) extends PseudoMetricSubsetSpace α where
  /-- Separation half of axiom `S₂`: `d(x, y) = 0 → x = y` (`main.tex:247`). -/
  eq_of_dist_eq_zero : ∀ {x y}, dist x y = 0 → x = y

namespace PseudoMetricSubsetSpace

variable {α : Type*}

/-- Shorthand for the underlying total preorder relation `M.preorder.le`. -/
abbrev le (M : PseudoMetricSubsetSpace α) (x y : α) : Prop :=
  M.preorder.le x y

/-- Four-element transitive-chain triangle inequality: if `w ⊑ x ⊑ y ⊑ z`, then
`d(w, z) ≤ d(w, x) + d(x, y) + d(y, z)`. -/
theorem dist_triangle_four (M : PseudoMetricSubsetSpace α) {w x y z : α}
    (hwx : M.le w x) (hxy : M.le x y) (hyz : M.le y z) :
    M.dist w z ≤ M.dist w x + M.dist x y + M.dist y z := by
  have hwy : M.le w y := M.preorder.le_trans hwx hxy
  have h1 : M.dist w z ≤ M.dist w y + M.dist y z := M.dist_triangle hwy hyz
  have h2 : M.dist w y ≤ M.dist w x + M.dist x y := M.dist_triangle hwx hxy
  linarith

/-- Reversing both the total preorder and distance arguments preserves `PseudoMetricSubsetSpace`
(Corollary 3 / `cor:reverse`, `main.tex:255-259`, generalized to pseudo-metric subset spaces). -/
def reverse (M : PseudoMetricSubsetSpace α) : PseudoMetricSubsetSpace α where
  preorder := M.preorder.reverse
  dist x y := M.dist y x
  dist_nonneg x y := M.dist_nonneg y x
  dist_self x := M.dist_self x
  dist_triangle hxy hyz := by
    have h := M.dist_triangle hyz hxy
    linarith

@[simp]
theorem reverse_preorder (M : PseudoMetricSubsetSpace α) :
    M.reverse.preorder = M.preorder.reverse := by
  rfl

@[simp]
theorem reverse_dist (M : PseudoMetricSubsetSpace α) (x y : α) :
    M.reverse.dist x y = M.dist y x := by
  rfl

/-- Reversing a `PseudoMetricSubsetSpace` twice recovers the original space. -/
@[simp]
theorem reverse_reverse (M : PseudoMetricSubsetSpace α) : M.reverse.reverse = M := by
  ext x y <;> rfl

end PseudoMetricSubsetSpace

namespace MetricSubsetSpace

variable {α : Type*}

/-- Axiom `S₂` in biconditional form: `d(x, y) = 0 ↔ x = y` (`main.tex:247`). -/
theorem dist_eq_zero_iff (M : MetricSubsetSpace α) {x y : α} :
    M.dist x y = 0 ↔ x = y :=
  ⟨M.eq_of_dist_eq_zero, fun h ↦ h ▸ M.dist_self x⟩

/-- Corollary 3 (`cor:reverse`, `main.tex:255-259`): Reversing both the total preorder
(`y ⊒ x ↔ x ⊑ y`) and the distance function (`d̃(y, x) = d(x, y)`) of a literal
`MetricSubsetSpace` yields a literal `MetricSubsetSpace`. -/
def reverse (M : MetricSubsetSpace α) : MetricSubsetSpace α where
  toPseudoMetricSubsetSpace := M.toPseudoMetricSubsetSpace.reverse
  eq_of_dist_eq_zero h := (M.eq_of_dist_eq_zero h).symm

@[simp]
theorem reverse_toPseudoMetricSubsetSpace (M : MetricSubsetSpace α) :
    M.reverse.toPseudoMetricSubsetSpace = M.toPseudoMetricSubsetSpace.reverse := by
  rfl

/-- Reversing a literal `MetricSubsetSpace` twice recovers the original space. -/
@[simp]
theorem reverse_reverse (M : MetricSubsetSpace α) : M.reverse.reverse = M := by
  ext x y <;> rfl

end MetricSubsetSpace

/-- Every standard metric space paired with any total preorder is a literal `MetricSubsetSpace`
(`main.tex:251`). -/
def metricSubsetSpaceOfMetricSpace {α : Type*} [MetricSpace α] (P : TotalPreorder α) :
    MetricSubsetSpace α where
  preorder := P
  dist := Dist.dist
  dist_nonneg _ _ := dist_nonneg
  dist_self := dist_self
  dist_triangle _ _ := dist_triangle _ _ _
  eq_of_dist_eq_zero := eq_of_dist_eq_zero

@[simp]
theorem metricSubsetSpaceOfMetricSpace_preorder {α : Type*} [MetricSpace α] (P : TotalPreorder α) :
    (metricSubsetSpaceOfMetricSpace P).preorder = P := by
  rfl

@[simp]
theorem metricSubsetSpaceOfMetricSpace_dist {α : Type*} [MetricSpace α] (P : TotalPreorder α)
    (x y : α) :
    (metricSubsetSpaceOfMetricSpace P).dist x y = dist x y := by
  rfl

/-- Non-vacuity witness: there exists a genuinely asymmetric literal `MetricSubsetSpace` on `ℝ`
(where `d(x, y) ≠ d(y, x)` for some `x, y`), showing that Definition 2 strictly generalizes
metric spaces. -/
theorem exists_asymmetric_metricSubsetSpace :
    ∃ M : MetricSubsetSpace ℝ, ∃ x y : ℝ, M.dist x y ≠ M.dist y x := by
  let M : MetricSubsetSpace ℝ :=
    { preorder := TotalPreorder.ofMap (fun x : ℝ ↦ x)
      dist := fun x y ↦ if x ≤ y then y - x else 2 * (x - y)
      dist_nonneg := fun x y ↦ by
        split_ifs with h <;> linarith
      dist_self := fun x ↦ by simp
      dist_triangle := fun {x y z} hxy hyz ↦ by
        have hxz : x ≤ z := le_trans hxy hyz
        simp only [TotalPreorder.ofMap_le] at hxy hyz
        simp only [hxy, hyz, hxz, ↓reduceIte]
        linarith
      eq_of_dist_eq_zero := fun {x y} h ↦ by
        split_ifs at h with hxy <;> linarith }
  refine ⟨M, 0, 1, ?_⟩
  change (if (0 : ℝ) ≤ 1 then (1 : ℝ) - 0 else 2 * (0 - 1)) ≠
    (if (1 : ℝ) ≤ 0 then (0 : ℝ) - 1 else 2 * (1 - 0))
  norm_num

end Papers.arxiv_1901_11453

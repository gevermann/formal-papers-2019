module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tai Do Duc, Bernhard Schmidt, "Unique
   Differences in Symmetric Subsets of $\mathbb{F}_p$", arXiv:1902.05195 (v1),
   https://arxiv.org/abs/1902.05195. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic

/-!
# Core Definitions for Unique Differences in Symmetric Subsets of $\mathbb{F}_p$

This module defines unique differences, unique sums, symmetric subsets, the extremal functions
$f(p)$ and $g(p)$, and the coefficient-matrix predicates for the linear system associated with a
symmetric subset of $\mathbb{F}_p$ having no unique difference.

## Main declarations

- `Papers.arxiv_1902_05195.HasUniqueDifference`: existence of a difference with a unique ordered
  pair representation in a finite subset of an additive abelian group.
- `Papers.arxiv_1902_05195.HasUniqueSum`: existence of a sum with a unique ordered pair
  representation.
- `Papers.arxiv_1902_05195.IsSymmetric`: closure of a finite subset under negation.
- `Papers.arxiv_1902_05195.hasUniqueDifference_iff_hasUniqueSum_of_isSymmetric`: equivalence of
  having a unique difference and having a unique sum for symmetric subsets.
- `Papers.arxiv_1902_05195.maxUniqueDiffCard`: the largest integer $f(p)$ such that every
  nonempty subset of $\mathbb{F}_p$ of cardinality at most $f(p)$ has a unique difference.
- `Papers.arxiv_1902_05195.maxSymUniqueDiffCard`: the largest integer $g(p)$ such that every
  nonempty symmetric subset of $\mathbb{F}_p$ of cardinality at most $g(p)$ has a unique difference.
- `Papers.arxiv_1902_05195.IsSymRep`: half-system of nonzero representatives for a symmetric
  subset of $\mathbb{F}_p$.
- `Papers.arxiv_1902_05195.IsTypeOneRowAt`, `Papers.arxiv_1902_05195.IsTypeTwoRowAt`,
  `Papers.arxiv_1902_05195.IsTypeThreeRow`, `Papers.arxiv_1902_05195.IsCoeffMatrix`: row
  classifications and coefficient matrix predicate for the linear system of Section 3.

## Source correspondence

Corresponds to Section 1 (Introduction, Problem 1.1) and Section 3 (Set-up, Eqs. (7)–(9)) of
`arXiv:1902.05195v1`.
-/

public section

namespace Papers.arxiv_1902_05195

/-! ### Unique differences, unique sums, and symmetric subsets -/

/-- A finite subset `A` of an additive abelian group has a *unique difference* if there is an
element `x` with a unique ordered pair `(a, b) ∈ A × A` satisfying `a - b = x`. -/
def HasUniqueDifference {G : Type*} [AddCommGroup G] (A : Finset G) : Prop :=
  ∃ x : G, ∃! p : G × G, p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 - p.2 = x

theorem hasUniqueDifference_def {G : Type*} [AddCommGroup G] (A : Finset G) :
    HasUniqueDifference A =
      (∃ x : G, ∃! p : G × G, p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 - p.2 = x) := by
  rfl

@[simp]
theorem hasUniqueDifference_iff {G : Type*} [AddCommGroup G] {A : Finset G} :
    HasUniqueDifference A ↔
      ∃ x : G, ∃! p : G × G, p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 - p.2 = x := by
  rfl

/-- A finite subset `A` of an additive abelian group has a *unique sum* if there is an element `x`
with a unique ordered pair `(a, b) ∈ A × A` satisfying `a + b = x`. -/
def HasUniqueSum {G : Type*} [AddCommGroup G] (A : Finset G) : Prop :=
  ∃ x : G, ∃! p : G × G, p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 + p.2 = x

theorem hasUniqueSum_def {G : Type*} [AddCommGroup G] (A : Finset G) :
    HasUniqueSum A =
      (∃ x : G, ∃! p : G × G, p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 + p.2 = x) := by
  rfl

@[simp]
theorem hasUniqueSum_iff {G : Type*} [AddCommGroup G] {A : Finset G} :
    HasUniqueSum A ↔
      ∃ x : G, ∃! p : G × G, p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 + p.2 = x := by
  rfl

/-- A finite subset `A` of an additive abelian group is *symmetric* if `a ∈ A ↔ -a ∈ A` for all
`a`. -/
def IsSymmetric {G : Type*} [AddCommGroup G] (A : Finset G) : Prop :=
  ∀ a : G, a ∈ A ↔ -a ∈ A

theorem isSymmetric_def {G : Type*} [AddCommGroup G] (A : Finset G) :
    IsSymmetric A = ∀ a : G, a ∈ A ↔ -a ∈ A := by
  rfl

@[simp]
theorem isSymmetric_iff {G : Type*} [AddCommGroup G] {A : Finset G} :
    IsSymmetric A ↔ ∀ a : G, a ∈ A ↔ -a ∈ A := by
  rfl

/-- If `A` is symmetric and `a ∈ A`, then `-a ∈ A`. -/
theorem IsSymmetric.neg_mem {G : Type*} [AddCommGroup G] {A : Finset G}
    (hA : IsSymmetric A) {a : G} (ha : a ∈ A) : -a ∈ A :=
  (hA a).mp ha

/-- If `A` is symmetric and `-a ∈ A`, then `a ∈ A`. -/
theorem IsSymmetric.of_neg_mem {G : Type*} [AddCommGroup G] {A : Finset G}
    (hA : IsSymmetric A) {a : G} (ha : -a ∈ A) : a ∈ A :=
  (hA a).mpr ha

/-- The full ambient finite group `Finset.univ` is symmetric. -/
theorem isSymmetric_univ {G : Type*} [AddCommGroup G] [Fintype G] :
    IsSymmetric (Finset.univ : Finset G) := by
  intro a
  simp

/-- The singleton `{0}` is symmetric. -/
theorem isSymmetric_singleton_zero {G : Type*} [AddCommGroup G] :
    IsSymmetric ({0} : Finset G) := by
  intro a
  simp

/-- The empty finset has no unique difference. -/
theorem not_hasUniqueDifference_empty {G : Type*} [AddCommGroup G] :
    ¬ HasUniqueDifference (∅ : Finset G) := by
  rintro ⟨x, ⟨a, b⟩, ⟨ha, -, -⟩, -⟩
  exact Finset.notMem_empty a ha

/-- Every singleton `{a}` has a unique difference (namely `0 = a - a`). -/
theorem hasUniqueDifference_singleton {G : Type*} [AddCommGroup G] (a : G) :
    HasUniqueDifference ({a} : Finset G) := by
  refine ⟨0, (a, a), ⟨Finset.mem_singleton_self a, Finset.mem_singleton_self a, sub_self a⟩, ?_⟩
  rintro ⟨u, v⟩ ⟨hu, hv, -⟩
  rw [Finset.mem_singleton] at hu hv
  exact Prod.ext hu hv

/-- In a finite additive abelian group of cardinality at least `2`, the full set `Finset.univ`
has no unique difference. -/
theorem not_hasUniqueDifference_univ {G : Type*} [AddCommGroup G] [Fintype G]
    (hG : 2 ≤ Fintype.card G) : ¬ HasUniqueDifference (Finset.univ : Finset G) := by
  rintro ⟨x, ⟨a, b⟩, ⟨-, -, hsub⟩, huniq⟩
  have h1 : 1 < Fintype.card G := by omega
  obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp h1
  have hdiff : u - v ≠ 0 := sub_ne_zero.mpr huv
  have hsub' : a + (u - v) - (b + (u - v)) = x := by
    calc a + (u - v) - (b + (u - v)) = a - b := by abel
    _ = x := hsub
  have h2 := huniq (a + (u - v), b + (u - v))
    ⟨Finset.mem_univ _, Finset.mem_univ _, hsub'⟩
  have ha : a + (u - v) = a := congrArg Prod.fst h2
  exact hdiff (add_left_cancel (ha.trans (add_zero a).symm))

/-- A symmetric subset of an additive abelian group has a unique difference if and only if it has
a unique sum. -/
theorem hasUniqueDifference_iff_hasUniqueSum_of_isSymmetric {G : Type*} [AddCommGroup G]
    {A : Finset G} (hA : IsSymmetric A) :
    HasUniqueDifference A ↔ HasUniqueSum A := by
  constructor
  · rintro ⟨x, ⟨a, b⟩, ⟨ha, hb, hab⟩, huniq⟩
    refine ⟨x, (a, -b), ⟨ha, hA.neg_mem hb, by rw [← sub_eq_add_neg]; exact hab⟩, ?_⟩
    rintro ⟨u, v⟩ ⟨hu, hv, huv⟩
    have h : (u, -v) = (a, b) :=
      huniq (u, -v) ⟨hu, hA.neg_mem hv, by rw [sub_neg_eq_add]; exact huv⟩
    have h1 : u = a := congrArg Prod.fst h
    have h2 : -v = b := congrArg Prod.snd h
    exact Prod.ext h1 (by rw [← h2, neg_neg])
  · rintro ⟨x, ⟨a, b⟩, ⟨ha, hb, hab⟩, huniq⟩
    refine ⟨x, (a, -b), ⟨ha, hA.neg_mem hb, by rw [sub_neg_eq_add]; exact hab⟩, ?_⟩
    rintro ⟨u, v⟩ ⟨hu, hv, huv⟩
    have h : (u, -v) = (a, b) :=
      huniq (u, -v) ⟨hu, hA.neg_mem hv, by rw [← sub_eq_add_neg]; exact huv⟩
    have h1 : u = a := congrArg Prod.fst h
    have h2 : -v = b := congrArg Prod.snd h
    exact Prod.ext h1 (by rw [← h2, neg_neg])

/-- A symmetric subset of an additive abelian group has a unique difference if and only if some
doubled element `2 • a` (`a ∈ A`) has `(a, -a)` as its unique difference representation in `A`. -/
theorem hasUniqueDifference_iff_exists_two_nsmul_of_isSymmetric {G : Type*} [AddCommGroup G]
    {A : Finset G} (hA : IsSymmetric A) :
    HasUniqueDifference A ↔
      ∃ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, b - c = 2 • a → b = a ∧ c = -a := by
  constructor
  · rintro ⟨x, ⟨a, b⟩, ⟨ha, hb, hab⟩, huniq⟩
    have hba : b = -a := by
      have hsym : (-b, -a) = (a, b) := huniq (-b, -a)
        ⟨hA.neg_mem hb, hA.neg_mem ha, by
          calc -b - -a = a - b := by abel
          _ = x := hab⟩
      have h1 : -b = a := congrArg Prod.fst hsym
      rw [← h1, neg_neg]
    subst hba
    refine ⟨a, ha, fun u hu v hv huv ↦ ?_⟩
    have hx : x = 2 • a := by rw [← hab, sub_neg_eq_add, two_nsmul]
    have h := huniq (u, v) ⟨hu, hv, by rw [hx]; exact huv⟩
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  · rintro ⟨a, ha, huniq⟩
    refine ⟨2 • a, (a, -a), ⟨ha, hA.neg_mem ha, by rw [sub_neg_eq_add, two_nsmul]⟩, ?_⟩
    rintro ⟨u, v⟩ ⟨hu, hv, huv⟩
    obtain ⟨rfl, rfl⟩ := huniq u hu v hv huv
    rfl

/-- A symmetric subset of an additive abelian group has no unique difference if and only if every
`a ∈ A` admits a pair `(b, c) ∈ A × A` distinct from `(a, -a)` with `b - c = 2 • a`. -/
theorem not_hasUniqueDifference_iff_of_isSymmetric {G : Type*} [AddCommGroup G]
    {A : Finset G} (hA : IsSymmetric A) :
    ¬ HasUniqueDifference A ↔
      ∀ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, (b ≠ a ∨ c ≠ -a) ∧ b - c = 2 • a := by
  rw [hasUniqueDifference_iff_exists_two_nsmul_of_isSymmetric hA]
  push Not
  constructor
  · intro h a ha
    obtain ⟨b, hb, c, hc, heq, hne⟩ := h a ha
    refine ⟨b, hb, c, hc, ?_, heq⟩
    by_cases hba : b = a
    · exact Or.inr (hne hba)
    · exact Or.inl hba
  · intro h a ha
    obtain ⟨b, hb, c, hc, hne, heq⟩ := h a ha
    refine ⟨b, hb, c, hc, heq, fun hba ↦ ?_⟩
    exact hne.resolve_left (not_not.mpr hba)

/-! ### Extremal functions `f(p)` and `g(p)` -/

/-- The largest integer `k` such that every nonempty subset of `ZMod p` of cardinality at most `k`
has a unique difference. -/
noncomputable def maxUniqueDiffCard (p : ℕ) : ℕ :=
  sSup {k : ℕ | ∀ A : Finset (ZMod p), A.Nonempty → A.card ≤ k → HasUniqueDifference A}

theorem maxUniqueDiffCard_def (p : ℕ) :
    maxUniqueDiffCard p =
      sSup {k : ℕ | ∀ A : Finset (ZMod p), A.Nonempty → A.card ≤ k → HasUniqueDifference A} := by
  rfl

/-- The largest integer `k` such that every nonempty symmetric subset of `ZMod p` of cardinality
at most `k` has a unique difference. -/
noncomputable def maxSymUniqueDiffCard (p : ℕ) : ℕ :=
  sSup {k : ℕ | ∀ A : Finset (ZMod p), A.Nonempty → IsSymmetric A → A.card ≤ k →
    HasUniqueDifference A}

theorem maxSymUniqueDiffCard_def (p : ℕ) :
    maxSymUniqueDiffCard p =
      sSup {k : ℕ | ∀ A : Finset (ZMod p), A.Nonempty → IsSymmetric A → A.card ≤ k →
        HasUniqueDifference A} := by
  rfl

private lemma bddAbove_uniqueDiffCardSet {p : ℕ} (hp : 2 ≤ p) :
    BddAbove {k : ℕ | ∀ A : Finset (ZMod p), A.Nonempty → A.card ≤ k → HasUniqueDifference A} := by
  have : NeZero p := ⟨by omega⟩
  refine ⟨p, fun k hk ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have huniv : ¬ HasUniqueDifference (Finset.univ : Finset (ZMod p)) := by
    apply not_hasUniqueDifference_univ
    rw [ZMod.card]
    exact hp
  have hcard : (Finset.univ : Finset (ZMod p)).card ≤ k := by
    rw [Finset.card_univ, ZMod.card]
    omega
  exact huniv (hk Finset.univ Finset.univ_nonempty hcard)

private lemma bddAbove_symUniqueDiffCardSet {p : ℕ} (hp : 2 ≤ p) :
    BddAbove {k : ℕ | ∀ A : Finset (ZMod p), A.Nonempty → IsSymmetric A → A.card ≤ k →
      HasUniqueDifference A} := by
  have : NeZero p := ⟨by omega⟩
  refine ⟨p, fun k hk ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have huniv : ¬ HasUniqueDifference (Finset.univ : Finset (ZMod p)) := by
    apply not_hasUniqueDifference_univ
    rw [ZMod.card]
    exact hp
  have hcard : (Finset.univ : Finset (ZMod p)).card ≤ k := by
    rw [Finset.card_univ, ZMod.card]
    omega
  exact huniv (hk Finset.univ Finset.univ_nonempty isSymmetric_univ hcard)

/-- For `2 ≤ p`, `k ≤ maxUniqueDiffCard p` holds if and only if every nonempty subset of `ZMod p`
of cardinality at most `k` has a unique difference. -/
theorem le_maxUniqueDiffCard_iff {p k : ℕ} (hp : 2 ≤ p) :
    k ≤ maxUniqueDiffCard p ↔
      ∀ A : Finset (ZMod p), A.Nonempty → A.card ≤ k → HasUniqueDifference A := by
  have hbdd := bddAbove_uniqueDiffCardSet hp
  have hne : {n : ℕ | ∀ A : Finset (ZMod p), A.Nonempty → A.card ≤ n →
      HasUniqueDifference A}.Nonempty :=
    ⟨0, fun A hA hcard ↦ absurd (Finset.Nonempty.card_pos hA) (by omega)⟩
  constructor
  · intro hk A hA hcard
    have hmem : maxUniqueDiffCard p ∈
        {n : ℕ | ∀ B : Finset (ZMod p), B.Nonempty → B.card ≤ n → HasUniqueDifference B} :=
      Nat.sSup_mem hne hbdd
    exact hmem A hA (hcard.trans hk)
  · intro hk
    exact le_csSup hbdd hk

/-- For `2 ≤ p`, `k ≤ maxSymUniqueDiffCard p` holds if and only if every nonempty symmetric subset
of `ZMod p` of cardinality at most `k` has a unique difference. -/
theorem le_maxSymUniqueDiffCard_iff {p k : ℕ} (hp : 2 ≤ p) :
    k ≤ maxSymUniqueDiffCard p ↔
      ∀ A : Finset (ZMod p), A.Nonempty → IsSymmetric A → A.card ≤ k → HasUniqueDifference A := by
  have hbdd := bddAbove_symUniqueDiffCardSet hp
  have hne : {n : ℕ | ∀ A : Finset (ZMod p), A.Nonempty → IsSymmetric A → A.card ≤ n →
      HasUniqueDifference A}.Nonempty :=
    ⟨0, fun A hA _ hcard ↦ absurd (Finset.Nonempty.card_pos hA) (by omega)⟩
  constructor
  · intro hk A hA hsym hcard
    have hmem : maxSymUniqueDiffCard p ∈
        {n : ℕ | ∀ B : Finset (ZMod p), B.Nonempty → IsSymmetric B → B.card ≤ n →
          HasUniqueDifference B} :=
      Nat.sSup_mem hne hbdd
    exact hmem A hA hsym (hcard.trans hk)
  · intro hk
    exact le_csSup hbdd hk

/-- For `2 ≤ p`, `maxSymUniqueDiffCard p < k` holds if and only if there exists a nonempty
symmetric subset of `ZMod p` of cardinality at most `k` with no unique difference. -/
theorem maxSymUniqueDiffCard_lt_iff {p k : ℕ} (hp : 2 ≤ p) :
    maxSymUniqueDiffCard p < k ↔
      ∃ A : Finset (ZMod p), A.Nonempty ∧ IsSymmetric A ∧ A.card ≤ k ∧ ¬ HasUniqueDifference A := by
  rw [← not_le, le_maxSymUniqueDiffCard_iff hp]
  push Not
  rfl

/-- For `2 ≤ p`, `maxUniqueDiffCard p` is at least `1`. -/
theorem one_le_maxUniqueDiffCard {p : ℕ} (hp : 2 ≤ p) : 1 ≤ maxUniqueDiffCard p := by
  rw [le_maxUniqueDiffCard_iff hp]
  intro A hA hcard
  have hcard1 : A.card = 1 := le_antisymm hcard (Finset.Nonempty.card_pos hA)
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard1
  exact hasUniqueDifference_singleton a

/-- For `2 ≤ p`, `maxSymUniqueDiffCard p` is at least `1`. -/
theorem one_le_maxSymUniqueDiffCard {p : ℕ} (hp : 2 ≤ p) : 1 ≤ maxSymUniqueDiffCard p := by
  rw [le_maxSymUniqueDiffCard_iff hp]
  intro A hA _ hcard
  have hcard1 : A.card = 1 := le_antisymm hcard (Finset.Nonempty.card_pos hA)
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard1
  exact hasUniqueDifference_singleton a

/-- For `2 ≤ p`, `maxUniqueDiffCard p ≤ maxSymUniqueDiffCard p`. -/
theorem maxUniqueDiffCard_le_maxSymUniqueDiffCard {p : ℕ} (hp : 2 ≤ p) :
    maxUniqueDiffCard p ≤ maxSymUniqueDiffCard p := by
  rw [le_maxSymUniqueDiffCard_iff hp]
  intro A hA _ hcard
  exact (le_maxUniqueDiffCard_iff hp).mp le_rfl A hA hcard

/-- For `2 ≤ p`, `maxSymUniqueDiffCard p` is strictly less than `p`. -/
theorem maxSymUniqueDiffCard_lt_self {p : ℕ} (hp : 2 ≤ p) :
    maxSymUniqueDiffCard p < p := by
  have : NeZero p := ⟨by omega⟩
  rw [maxSymUniqueDiffCard_lt_iff hp]
  refine ⟨Finset.univ, Finset.univ_nonempty, isSymmetric_univ, ?_, ?_⟩
  · rw [Finset.card_univ, ZMod.card]
  · apply not_hasUniqueDifference_univ
    rw [ZMod.card]
    exact hp

/-! ### Half-system representatives and coefficient-matrix predicates (Section 3) -/

/-- A function `a : Fin m → ZMod p` is a *symmetric half-representation* of a subset `A` if its
values are nonzero elements of `A`, pairwise satisfy `a i ≠ ±a j`, and `A` consists precisely of
`±a i` together with `0` (when `0 ∈ A`). -/
def IsSymRep {p m : ℕ} (A : Finset (ZMod p)) (a : Fin m → ZMod p) : Prop :=
  (∀ i : Fin m, a i ≠ 0) ∧
  (∀ i : Fin m, a i ∈ A) ∧
  (∀ i j : Fin m, i ≠ j → a i ≠ a j ∧ a i ≠ -a j) ∧
  (∀ x ∈ A, x = 0 ∨ ∃ i : Fin m, x = a i ∨ x = -a i)

theorem isSymRep_def {p m : ℕ} (A : Finset (ZMod p)) (a : Fin m → ZMod p) :
    IsSymRep A a =
      ((∀ i : Fin m, a i ≠ 0) ∧
       (∀ i : Fin m, a i ∈ A) ∧
       (∀ i j : Fin m, i ≠ j → a i ≠ a j ∧ a i ≠ -a j) ∧
       (∀ x ∈ A, x = 0 ∨ ∃ i : Fin m, x = a i ∨ x = -a i)) := by
  rfl

@[simp]
theorem isSymRep_iff {p m : ℕ} {A : Finset (ZMod p)} {a : Fin m → ZMod p} :
    IsSymRep A a ↔
      (∀ i : Fin m, a i ≠ 0) ∧
      (∀ i : Fin m, a i ∈ A) ∧
      (∀ i j : Fin m, i ≠ j → a i ≠ a j ∧ a i ≠ -a j) ∧
      (∀ x ∈ A, x = 0 ∨ ∃ i : Fin m, x = a i ∨ x = -a i) := by
  rfl

/-- An integer row vector `v : Fin m → ℤ` is of *type 1 at index `i`* if it has entry `3` at `i`,
entry `±1` at some `j ≠ i`, and `0` elsewhere. -/
def IsTypeOneRowAt {m : ℕ} (i : Fin m) (v : Fin m → ℤ) : Prop :=
  ∃ (j : Fin m) (s : ℤ), j ≠ i ∧ (s = 1 ∨ s = -1) ∧
    v = fun k ↦ if k = i then 3 else if k = j then s else 0

theorem isTypeOneRowAt_def {m : ℕ} (i : Fin m) (v : Fin m → ℤ) :
    IsTypeOneRowAt i v =
      (∃ (j : Fin m) (s : ℤ), j ≠ i ∧ (s = 1 ∨ s = -1) ∧
        v = fun k ↦ if k = i then 3 else if k = j then s else 0) := by
  rfl

@[simp]
theorem isTypeOneRowAt_iff {m : ℕ} {i : Fin m} {v : Fin m → ℤ} :
    IsTypeOneRowAt i v ↔
      ∃ (j : Fin m) (s : ℤ), j ≠ i ∧ (s = 1 ∨ s = -1) ∧
        v = fun k ↦ if k = i then 3 else if k = j then s else 0 := by
  rfl

/-- An integer row vector `v : Fin d → ℤ` is of *type 1* if it has exactly one entry `3`, exactly
one entry `±1`, and `0` elsewhere. -/
def IsTypeOneRow {d : ℕ} (v : Fin d → ℤ) : Prop :=
  ∃ i : Fin d, IsTypeOneRowAt i v

theorem isTypeOneRow_def {d : ℕ} (v : Fin d → ℤ) :
    IsTypeOneRow v = ∃ i : Fin d, IsTypeOneRowAt i v := by
  rfl

@[simp]
theorem isTypeOneRow_iff {d : ℕ} {v : Fin d → ℤ} :
    IsTypeOneRow v ↔ ∃ i : Fin d, IsTypeOneRowAt i v := by
  rfl

/-- An integer row vector `v : Fin m → ℤ` is of *type 2 at index `i`* (with `hasZero` tracking
whether `0 ∈ A`) if it has entry `2` at `i`, either one entry `±1` at some `j ≠ i` (only when
`hasZero` holds) or two entries `±1` at distinct indices `j, l ≠ i`, and `0` elsewhere. -/
def IsTypeTwoRowAt {m : ℕ} (hasZero : Prop) (i : Fin m) (v : Fin m → ℤ) : Prop :=
  (hasZero ∧ ∃ (j : Fin m) (s : ℤ), j ≠ i ∧ (s = 1 ∨ s = -1) ∧
    v = fun k ↦ if k = i then 2 else if k = j then s else 0) ∨
  (∃ (j l : Fin m) (s t : ℤ), j ≠ i ∧ l ≠ i ∧ j ≠ l ∧
    (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧
    v = fun k ↦ if k = i then 2 else if k = j then s else if k = l then t else 0)

theorem isTypeTwoRowAt_def {m : ℕ} (hasZero : Prop) (i : Fin m) (v : Fin m → ℤ) :
    IsTypeTwoRowAt hasZero i v =
      ((hasZero ∧ ∃ (j : Fin m) (s : ℤ), j ≠ i ∧ (s = 1 ∨ s = -1) ∧
        v = fun k ↦ if k = i then 2 else if k = j then s else 0) ∨
      (∃ (j l : Fin m) (s t : ℤ), j ≠ i ∧ l ≠ i ∧ j ≠ l ∧
        (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧
        v = fun k ↦ if k = i then 2 else if k = j then s else if k = l then t else 0)) := by
  rfl

@[simp]
theorem isTypeTwoRowAt_iff {m : ℕ} {hasZero : Prop} {i : Fin m} {v : Fin m → ℤ} :
    IsTypeTwoRowAt hasZero i v ↔
      (hasZero ∧ ∃ (j : Fin m) (s : ℤ), j ≠ i ∧ (s = 1 ∨ s = -1) ∧
        v = fun k ↦ if k = i then 2 else if k = j then s else 0) ∨
      (∃ (j l : Fin m) (s t : ℤ), j ≠ i ∧ l ≠ i ∧ j ≠ l ∧
        (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧
        v = fun k ↦ if k = i then 2 else if k = j then s else if k = l then t else 0) := by
  rfl

/-- An integer row vector `v : Fin d → ℤ` is of *type 3* if it has exactly one entry `3` and all
remaining entries are `0`. -/
def IsTypeThreeRow {d : ℕ} (v : Fin d → ℤ) : Prop :=
  ∃ i : Fin d, v = fun k ↦ if k = i then 3 else 0

theorem isTypeThreeRow_def {d : ℕ} (v : Fin d → ℤ) :
    IsTypeThreeRow v = ∃ i : Fin d, v = fun k ↦ if k = i then 3 else 0 := by
  rfl

@[simp]
theorem isTypeThreeRow_iff {d : ℕ} {v : Fin d → ℤ} :
    IsTypeThreeRow v ↔ ∃ i : Fin d, v = fun k ↦ if k = i then 3 else 0 := by
  rfl

/-- Predicate stating that `M : Matrix (Fin m) (Fin m) ℤ` is a coefficient matrix of type-1 and
type-2 homogeneous linear equations satisfied by the symmetric half-representation
`a : Fin m → ZMod p` of `A`. -/
def IsCoeffMatrix {p m : ℕ} (A : Finset (ZMod p)) (a : Fin m → ZMod p)
    (M : Matrix (Fin m) (Fin m) ℤ) : Prop :=
  IsSymRep A a ∧
  (∀ i : Fin m, ∑ j : Fin m, (M i j : ZMod p) * a j = 0) ∧
  (∀ i : Fin m, IsTypeOneRowAt i (M i) ∨ IsTypeTwoRowAt ((0 : ZMod p) ∈ A) i (M i))

theorem isCoeffMatrix_def {p m : ℕ} (A : Finset (ZMod p)) (a : Fin m → ZMod p)
    (M : Matrix (Fin m) (Fin m) ℤ) :
    IsCoeffMatrix A a M =
      (IsSymRep A a ∧
       (∀ i : Fin m, ∑ j : Fin m, (M i j : ZMod p) * a j = 0) ∧
       (∀ i : Fin m, IsTypeOneRowAt i (M i) ∨ IsTypeTwoRowAt ((0 : ZMod p) ∈ A) i (M i))) := by
  rfl

@[simp]
theorem isCoeffMatrix_iff {p m : ℕ} {A : Finset (ZMod p)} {a : Fin m → ZMod p}
    {M : Matrix (Fin m) (Fin m) ℤ} :
    IsCoeffMatrix A a M ↔
      IsSymRep A a ∧
      (∀ i : Fin m, ∑ j : Fin m, (M i j : ZMod p) * a j = 0) ∧
      (∀ i : Fin m, IsTypeOneRowAt i (M i) ∨ IsTypeTwoRowAt ((0 : ZMod p) ∈ A) i (M i)) := by
  rfl

/-! ### Row-property helper lemmas -/

/-- A type-1 row at index `i` has entry `3` at `i`. -/
theorem IsTypeOneRowAt.apply_self {m : ℕ} {i : Fin m} {v : Fin m → ℤ}
    (hv : IsTypeOneRowAt i v) : v i = 3 := by
  rcases hv with ⟨j, s, -, -, rfl⟩
  simp

/-- A type-2 row at index `i` has entry `2` at `i`. -/
theorem IsTypeTwoRowAt.apply_self {m : ℕ} {hasZero : Prop} {i : Fin m} {v : Fin m → ℤ}
    (hv : IsTypeTwoRowAt hasZero i v) : v i = 2 := by
  rcases hv with ⟨-, j, s, -, -, rfl⟩ | ⟨j, l, s, t, -, -, -, -, -, rfl⟩ <;> simp

/-- A row cannot simultaneously be of type 1 and of type 2 at the same index `i`. -/
theorem IsTypeOneRowAt.not_isTypeTwoRowAt {m : ℕ} {hasZero : Prop} {i : Fin m} {v : Fin m → ℤ}
    (hv : IsTypeOneRowAt i v) : ¬ IsTypeTwoRowAt hasZero i v := by
  intro h2
  have h1 := hv.apply_self
  have h2' := h2.apply_self
  omega

/-- The sum of entries of a type-1 row is even. -/
theorem IsTypeOneRowAt.even_sum {m : ℕ} {i : Fin m} {v : Fin m → ℤ}
    (hv : IsTypeOneRowAt i v) : Even (∑ k : Fin m, v k) := by
  rcases hv with ⟨j, s, hji, hs, rfl⟩
  have hsum : (∑ k : Fin m, if k = i then (3 : ℤ) else if k = j then s else 0) = 3 + s := by
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun k : Fin m ↦ if k = i then (3 : ℤ) else if k = j then s else 0) (Finset.mem_univ i)
    rw [← hsplit]
    simp only [↓reduceIte]
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
    have h1 : (∑ k ∈ Finset.univ.erase i,
        if k = i then (3 : ℤ) else if k = j then s else 0) = s := by
      rw [Finset.sum_eq_single j]
      · simp [hji]
      · intro k hk hkj
        have hki : k ≠ i := (Finset.mem_erase.mp hk).1
        simp [hki, hkj]
      · intro h
        exact absurd hj_mem h
    rw [h1]
  rw [hsum]
  rcases hs with rfl | rfl
  · exact ⟨2, by ring⟩
  · exact ⟨1, by ring⟩

/-- When `hasZero` fails, the sum of entries of a type-2 row is even. -/
theorem IsTypeTwoRowAt.even_sum_of_not_hasZero {m : ℕ} {hasZero : Prop} {i : Fin m}
    {v : Fin m → ℤ} (hzero : ¬ hasZero) (hv : IsTypeTwoRowAt hasZero i v) :
    Even (∑ k : Fin m, v k) := by
  rcases hv with ⟨hz, -⟩ | ⟨j, l, s, t, hji, hli, hjl, hs, ht, rfl⟩
  · exact absurd hz hzero
  · have hsum : (∑ k : Fin m,
        if k = i then (2 : ℤ) else if k = j then s else if k = l then t else 0) = 2 + s + t := by
      have h1 := Finset.add_sum_erase Finset.univ
        (fun k : Fin m ↦ if k = i then (2 : ℤ) else if k = j then s else if k = l then t else 0)
        (Finset.mem_univ i)
      rw [← h1]
      simp only [↓reduceIte]
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
      have h2 := Finset.add_sum_erase (Finset.univ.erase i)
        (fun k : Fin m ↦ if k = i then (2 : ℤ) else if k = j then s else if k = l then t else 0)
        hj_mem
      rw [← h2]
      simp only [hji, ↓reduceIte]
      have hl_mem : l ∈ (Finset.univ.erase i).erase j :=
        Finset.mem_erase.mpr ⟨hjl.symm, Finset.mem_erase.mpr ⟨hli, Finset.mem_univ l⟩⟩
      have h3 : (∑ k ∈ (Finset.univ.erase i).erase j,
          if k = i then (2 : ℤ) else if k = j then s else if k = l then t else 0) = t := by
        rw [Finset.sum_eq_single l]
        · simp [hli, hjl.symm]
        · intro k hk hkl
          have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
          have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp [hki, hkj, hkl]
        · intro h
          exact absurd hl_mem h
      rw [h3]
      ring
    rw [hsum]
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
    · exact ⟨2, by ring⟩
    · exact ⟨1, by ring⟩
    · exact ⟨1, by ring⟩
    · exact ⟨0, by ring⟩

/-- When `0 ∉ A`, every row of a coefficient matrix `M` has an even entry sum. -/
theorem IsCoeffMatrix.even_row_sum {p m : ℕ} {A : Finset (ZMod p)} {a : Fin m → ZMod p}
    {M : Matrix (Fin m) (Fin m) ℤ} (hM : IsCoeffMatrix A a M) (hzero : (0 : ZMod p) ∉ A)
    (i : Fin m) : Even (∑ j : Fin m, M i j) := by
  rcases hM.2.2 i with h1 | h2
  · exact h1.even_sum
  · exact h2.even_sum_of_not_hasZero hzero

/-- The reduction modulo `p` of a coefficient matrix `M` annihilates the half-representation
vector `a`. -/
theorem IsCoeffMatrix.mulVec_eq_zero {p m : ℕ} {A : Finset (ZMod p)} {a : Fin m → ZMod p}
    {M : Matrix (Fin m) (Fin m) ℤ} (hM : IsCoeffMatrix A a M) :
    Matrix.mulVec (M.map (Int.castRingHom (ZMod p))) a = 0 := by
  ext i
  simp [Matrix.mulVec, dotProduct, hM.2.1 i]

/-- The squared Euclidean norm of a type-1 row equals `10`. -/
theorem IsTypeOneRowAt.sum_sq_eq {m : ℕ} {i : Fin m} {v : Fin m → ℤ}
    (hv : IsTypeOneRowAt i v) : ∑ k : Fin m, (v k) ^ 2 = 10 := by
  rcases hv with ⟨j, s, hji, hs, rfl⟩
  have h1 := Finset.add_sum_erase Finset.univ
    (fun k : Fin m ↦ (if k = i then (3 : ℤ) else if k = j then s else 0) ^ 2)
    (Finset.mem_univ i)
  rw [← h1]
  simp only [↓reduceIte]
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
  have h2 : (∑ k ∈ Finset.univ.erase i,
      (if k = i then (3 : ℤ) else if k = j then s else 0) ^ 2) = s ^ 2 := by
    rw [Finset.sum_eq_single j]
    · simp [hji]
    · intro k hk hkj
      have hki : k ≠ i := (Finset.mem_erase.mp hk).1
      simp [hki, hkj]
    · intro h
      exact absurd hj_mem h
  rw [h2]
  rcases hs with rfl | rfl <;> norm_num

end Papers.arxiv_1902_05195

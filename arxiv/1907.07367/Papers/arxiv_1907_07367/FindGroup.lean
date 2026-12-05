module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zekun Ye, Yunqi Huang, Lvzhou Li, and
   Yuyi Wang, "Query complexity of generalized Simon's problem", arXiv:1907.07367v6
   (Information and Computation, 104790, 2021; DOI: 10.1016/j.ic.2021.104790),
   https://arxiv.org/abs/1907.07367v6. Original paper copyright (c) 2019-2021 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_1907_07367.Preliminaries

import Mathlib.Tactic.Ring

/-!
# Coset Intersections, Basis Recovery, and the `findGroup` Subroutine

This module formalizes the coset-intersection lemma, the complementary-basis recovery lemma,
sequential decision-tree combinators (`dtreeBind`, `queryFinsetTree`, `CacheValid`), the
adaptive recursive decision-tree subroutine `findGroupTree` (together with its inner and outer
loop trees `findGroupInnerLoop` and `findGroupOuterLoop`), its full correctness specification, and
its query-complexity bounds for generalized Simon's problem (`arXiv:1907.07367v6`) under standard
Lean axioms.

## Main definitions

- `Papers.arxiv_1907_07367.dtreeBind`, `Papers.arxiv_1907_07367.queryFinsetTree`,
  `Papers.arxiv_1907_07367.CacheValid`: decision-tree composition, list-indexed query caching
  trees, and partial-cache validity.
- `Papers.arxiv_1907_07367.pickFreshVec`, `Papers.arxiv_1907_07367.findInnerCollision`,
  `Papers.arxiv_1907_07367.outerToQuery`, `Papers.arxiv_1907_07367.findOuterCollision`:
  canonical vector selection, inner/outer collision lookups, and remaining subspace queries.
- `Papers.arxiv_1907_07367.findGroupInnerLoop`, `Papers.arxiv_1907_07367.findGroupOuterLoop`,
  `Papers.arxiv_1907_07367.findGroupTree`: genuine adaptive decision trees implementing the
  recursive subgroup-avoiding search without inspecting $S$ or $f$ outside oracle queries.

## Main results

- `Papers.arxiv_1907_07367.lemma_coset`: a nontrivial coset $V + w$ of an $(n - k)$-dimensional
  subspace $V \le \mathbb{F}_p^n$ disjoint from a $k$-dimensional subgroup $S$ intersects $S$
  nonemptily.
- `Papers.arxiv_1907_07367.lemma_findS`: lifting a basis of a complement $W$ of $V \sqcup S_2$
  along cosets of $V$ into $S$ extends $S_2$ to a generating set of $S$.
- `Papers.arxiv_1907_07367.findGroupTree_spec`, `Papers.arxiv_1907_07367.lemma_querytime_bot`,
  `Papers.arxiv_1907_07367.lemma_querytime_ne_bot`: unified correctness and query-complexity
  theorems for $A = \bot$ and $1 \le d$, plus a two-stage concrete non-vacuity check on
  `example1Func` (`Papers.arxiv_1907_07367.findGroupTree_example1_witness`).

## Source correspondence

- `GSP_new.tex` (`arXiv:1907.07367v6`):
  - Algorithm  (`GSP_new.tex:667-692`):
    `Papers.arxiv_1907_07367.findGroupInnerLoop`,
    `Papers.arxiv_1907_07367.findGroupOuterLoop`, `Papers.arxiv_1907_07367.findGroupTree`,
    `Papers.arxiv_1907_07367.findGroupTree_spec`.
  - Lemma  (`GSP_new.tex:700-713`):
    `Papers.arxiv_1907_07367.lemma_querytime_bot`,
    `Papers.arxiv_1907_07367.lemma_querytime_ne_bot`.
    Note on `GSP_new.tex:702`: v6 states *"If $A \neq \{0^n\}$, the number of queries is
    $p^d - 1 + (k_2 - k_1)\cdot(p^d - p^{d-1})$. If $A = \{0^n\}$, the number of queries is at
    most $p^d - 1 + (k_2 - k_1)$,"* whereas the proof at `GSP_new.tex:709-711` establishes $\le$
    for $A \neq \{0^n\}$ and $=$ for $A = \{0^n\}$; `lemma_querytime_bot` proves exact equality
    for $A = \bot$ and `lemma_querytime_ne_bot` proves the upper bound $\le$ for $1 \le d$.
  - Lemma  (`GSP_new.tex:756-767`):
    `Papers.arxiv_1907_07367.lemma_coset`.
  - Lemma  (`GSP_new.tex:769-793`):
    `Papers.arxiv_1907_07367.lemma_findS`.
-/

public section

namespace Papers.arxiv_1907_07367

open PaperLib.QueryComplexity

section CosetAndBasisLemmas

/-- Any coset $V + w$ with $w \notin V$ of a subspace $V \le \mathbb{F}_p^n$ of rank $n - k$
disjoint from a rank-$k$ subspace $S$ intersects $S$ nonemptily. -/
theorem lemma_coset {p n k : ℕ} [Fact p.Prime]
    {V S : Submodule (ZMod p) (Fin n → ZMod p)}
    (hVS : V ⊓ S = ⊥) (hV : Module.finrank (ZMod p) V = n - k)
    (hS : Module.finrank (ZMod p) S = k) (hk : k ≤ n)
    {w : Fin n → ZMod p} (hw : w ∉ V) :
    (coset V w ∩ (S : Set (Fin n → ZMod p))).Nonempty := by
  have hne : (V ⊔ (ZMod p ∙ w)) ⊓ S ≠ ⊥ := by
    intro hbot
    have hsup_rank :
        Module.finrank (ZMod p) ↥(V ⊔ (ZMod p ∙ w)) = Module.finrank (ZMod p) V + 1 :=
      Submodule.finrank_sup_span_singleton hw
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq (V ⊔ (ZMod p ∙ w)) S
    rw [hbot, finrank_bot, add_zero, hsup_rank, hV, hS] at hsum
    have hle : Module.finrank (ZMod p) ↥((V ⊔ (ZMod p ∙ w)) ⊔ S) ≤ n := by
      simpa only [Module.finrank_fin_fun] using Submodule.finrank_le ((V ⊔ (ZMod p ∙ w)) ⊔ S)
    omega
  have hempty : coset V w ∩ (S : Set (Fin n → ZMod p)) ≠ ∅ := by
    intro hem
    exact hne ((fact_join hVS hw).mpr hem)
  exact Set.nonempty_iff_ne_empty.mpr hempty

/-- Given $V, S, S_2, W \le \mathbb{F}_p^n$ with $V \sqcap S = \bot$, $\dim V = n - k$,
$\dim S = k \le n$, $S_2 \le S$, and $W$ complementary to $V \sqcup S_2$, lifting a basis
$b_W$ of $W$ along cosets $V + b_W(i)$ to elements $s_i \in S$ yields
$S_2 \sqcup \mathrm{span}\{s_i\} = S$. -/
theorem lemma_findS {p n k : ℕ} [Fact p.Prime] {ι : Type*}
    {V S S₂ W : Submodule (ZMod p) (Fin n → ZMod p)}
    (hVS : V ⊓ S = ⊥) (hV : Module.finrank (ZMod p) V = n - k)
    (hS : Module.finrank (ZMod p) S = k) (hk : k ≤ n)
    (hS₂ : S₂ ≤ S) (hW : IsCompl (V ⊔ S₂) W)
    (bW : Module.Basis ι (ZMod p) W) (s : ι → (Fin n → ZMod p))
    (hs : ∀ i, s i ∈ coset V (bW i : Fin n → ZMod p) ∧ s i ∈ S) :
    S₂ ⊔ Submodule.span (ZMod p) (Set.range s) = S := by
  have _ : Finite ι := Finite.of_injective bW bW.linearIndependent.injective
  have _ : Fintype ι := Fintype.ofFinite ι
  have hrel :
      ∀ v : Fin n → ZMod p, v ∈ S₂ →
        ∀ γ : ι → ZMod p, v + ∑ i : ι, γ i • s i = 0 → ∀ i, γ i = 0 := by
    intro v hv γ hsum
    have hu : ∀ i, s i - (bW i : Fin n → ZMod p) ∈ V :=
      fun i ↦ mem_coset_iff.mp (hs i).1
    have hsplit :
        (v + ∑ i : ι, γ i • (s i - (bW i : Fin n → ZMod p))) +
          ∑ i : ι, γ i • (bW i : Fin n → ZMod p) = 0 := by
      calc (v + ∑ i : ι, γ i • (s i - (bW i : Fin n → ZMod p))) +
            ∑ i : ι, γ i • (bW i : Fin n → ZMod p)
          = v + ∑ i : ι, (γ i • (s i - (bW i : Fin n → ZMod p)) +
              γ i • (bW i : Fin n → ZMod p)) := by rw [add_assoc, ← Finset.sum_add_distrib]
        _ = v + ∑ i : ι, γ i • s i := by
            refine congrArg (v + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
            rw [← smul_add, sub_add_cancel]
        _ = 0 := hsum
    have hVS₂_mem : v + ∑ i : ι, γ i • (s i - (bW i : Fin n → ZMod p)) ∈ V ⊔ S₂ := by
      refine Submodule.add_mem _ (Submodule.mem_sup_right hv) ?_
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ (γ i) (Submodule.mem_sup_left (hu i))
    have hW_mem : ∑ i : ι, γ i • (bW i : Fin n → ZMod p) ∈ W :=
      Submodule.sum_mem W fun i _ ↦ Submodule.smul_mem W (γ i) (bW i).2
    have hW_neg : ∑ i : ι, γ i • (bW i : Fin n → ZMod p) ∈ V ⊔ S₂ := by
      have heq : ∑ i : ι, γ i • (bW i : Fin n → ZMod p) =
          -(v + ∑ i : ι, γ i • (s i - (bW i : Fin n → ZMod p))) :=
        eq_neg_of_add_eq_zero_right hsplit
      rw [heq]
      exact Submodule.neg_mem _ hVS₂_mem
    have hW_zero : ∑ i : ι, γ i • (bW i : Fin n → ZMod p) = 0 := by
      have hbot : ∑ i : ι, γ i • (bW i : Fin n → ZMod p) ∈ (V ⊔ S₂) ⊓ W := ⟨hW_neg, hW_mem⟩
      rw [hW.inf_eq_bot] at hbot
      exact (Submodule.mem_bot (ZMod p)).mp hbot
    have hW_sub : W.subtype (∑ i : ι, γ i • bW i) = 0 := by
      simpa only [map_sum, map_smul, Submodule.coe_subtype] using hW_zero
    have hW_eq : ∑ i : ι, γ i • bW i = 0 := W.injective_subtype (by simpa using hW_sub)
    exact Fintype.linearIndependent_iff.mp bW.linearIndependent γ hW_eq
  have hli : LinearIndependent (ZMod p) s := by
    rw [Fintype.linearIndependent_iff]
    intro γ hsum
    exact hrel 0 (Submodule.zero_mem S₂) γ (by simpa only [zero_add] using hsum)
  have hdisj : S₂ ⊓ Submodule.span (ZMod p) (Set.range s) = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxS₂, hxspan⟩
    obtain ⟨γ, hγ⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod p)).mp hxspan
    have hzero : (-x) + ∑ i : ι, γ i • s i = 0 := by
      rw [hγ, neg_add_cancel]
    have hγ0 := hrel (-x) (Submodule.neg_mem S₂ hxS₂) γ hzero
    have hx0 : x = 0 := by
      rw [← hγ]
      simp [hγ0]
    simpa only [Submodule.mem_bot] using hx0
  have hVS₂_inf : V ⊓ S₂ = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxV, hxS₂⟩
    have hxbot : x ∈ V ⊓ S := ⟨hxV, hS₂ hxS₂⟩
    rwa [hVS] at hxbot
  have hVS₂_rank :
      Module.finrank (ZMod p) ↥(V ⊔ S₂) = (n - k) + Module.finrank (ZMod p) S₂ := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq V S₂
    rw [hVS₂_inf, finrank_bot, add_zero, hV] at hsum
    exact hsum
  have hW_rank : Module.finrank (ZMod p) W = k - Module.finrank (ZMod p) S₂ := by
    have hcomp := Submodule.finrank_add_eq_of_isCompl hW
    rw [Module.finrank_fin_fun, hVS₂_rank] at hcomp
    have hS₂_le : Module.finrank (ZMod p) S₂ ≤ k := by
      simpa only [hS] using Submodule.finrank_mono hS₂
    omega
  have hspan_rank :
      Module.finrank (ZMod p) ↥(Submodule.span (ZMod p) (Set.range s)) =
        k - Module.finrank (ZMod p) S₂ := by
    rw [finrank_span_eq_card hli, ← Module.finrank_eq_card_basis bW, hW_rank]
  have htotal_rank :
      Module.finrank (ZMod p) ↥(S₂ ⊔ Submodule.span (ZMod p) (Set.range s)) =
        Module.finrank (ZMod p) S := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq S₂ (Submodule.span (ZMod p) (Set.range s))
    rw [hdisj, finrank_bot, add_zero, hspan_rank] at hsum
    rw [hsum, hS]
    have hS₂_le : Module.finrank (ZMod p) S₂ ≤ k := by
      simpa only [hS] using Submodule.finrank_mono hS₂
    omega
  have hle : S₂ ⊔ Submodule.span (ZMod p) (Set.range s) ≤ S := by
    refine sup_le hS₂ (Submodule.span_le.mpr ?_)
    rintro _ ⟨i, rfl⟩
    exact (hs i).2
  exact Submodule.eq_of_le_of_finrank_eq hle htotal_rank

end CosetAndBasisLemmas

section DTreeCombinators

/-- Sequential composition of deterministic decision trees: runs `t₁` to obtain an intermediate
output `o₁ : O₁`, then runs `t₂ o₁`. -/
def dtreeBind {I A O₁ O₂ : Type*} :
    QueryComplexity.DTree I A O₁ → (O₁ → QueryComplexity.DTree I A O₂) →
      QueryComplexity.DTree I A O₂
  | .leaf o, k => k o
  | .node i next, k => .node i fun a ↦ dtreeBind (next a) k

/-- Definitional equality for `Papers.arxiv_1907_07367.dtreeBind`. -/
lemma dtreeBind_def {I A O₁ O₂ : Type*} (t₁ : QueryComplexity.DTree I A O₁)
    (t₂ : O₁ → QueryComplexity.DTree I A O₂) :
    dtreeBind t₁ t₂ =
      match t₁ with
      | .leaf o => t₂ o
      | .node i next => .node i fun a ↦ dtreeBind (next a) t₂ := by
  cases t₁ <;> rfl

/-- Binding a leaf decision tree `QueryComplexity.DTree.leaf` reduces directly to `t₂ o`. -/
@[simp, grind =]
lemma dtreeBind_leaf {I A O₁ O₂ : Type*} (o : O₁)
    (t₂ : O₁ → QueryComplexity.DTree I A O₂) :
    dtreeBind (.leaf o) t₂ = t₂ o := by
  rfl

/-- Binding a query node `QueryComplexity.DTree.node` pushes `dtreeBind` into each branch. -/
@[simp, grind =]
lemma dtreeBind_node {I A O₁ O₂ : Type*} (i : I)
    (next : A → QueryComplexity.DTree I A O₁) (t₂ : O₁ → QueryComplexity.DTree I A O₂) :
    dtreeBind (.node i next) t₂ = .node i fun a ↦ dtreeBind (next a) t₂ := by
  rfl

/-- Evaluating `Papers.arxiv_1907_07367.dtreeBind` on `x` evaluates `t₁` on `x` and passes its
output to `t₂`. -/
@[simp, grind =]
lemma eval_dtreeBind {I A O₁ O₂ : Type*} (t₁ : QueryComplexity.DTree I A O₁)
    (t₂ : O₁ → QueryComplexity.DTree I A O₂) (x : I → A) :
    (dtreeBind t₁ t₂).eval x = (t₂ (t₁.eval x)).eval x := by
  induction t₁ with
  | leaf o => rfl
  | node i next ih =>
    rw [dtreeBind_node, QueryComplexity.DTree.eval_node, ih, QueryComplexity.DTree.eval_node]

/-- The path query cost of `Papers.arxiv_1907_07367.dtreeBind` on `x` is the sum of the path
costs of `t₁` and `t₂ (t₁.eval x)`. -/
@[simp, grind =]
lemma cost_dtreeBind {I A O₁ O₂ : Type*} (t₁ : QueryComplexity.DTree I A O₁)
    (t₂ : O₁ → QueryComplexity.DTree I A O₂) (x : I → A) :
    (dtreeBind t₁ t₂).cost x = t₁.cost x + (t₂ (t₁.eval x)).cost x := by
  induction t₁ with
  | leaf o =>
    rw [dtreeBind_leaf, QueryComplexity.DTree.cost_leaf, QueryComplexity.DTree.eval_leaf, zero_add]
  | node i next ih =>
    rw [dtreeBind_node, QueryComplexity.DTree.cost_node, ih,
      QueryComplexity.DTree.eval_node, QueryComplexity.DTree.cost_node, Nat.add_assoc]

/-- Queries every index in `L : List I` sequentially from head to tail and updates the partial
cache `cache : I → Option A` with the observed oracle answers. -/
def queryFinsetTree {I A : Type*} [DecidableEq I] :
    List I → (I → Option A) → QueryComplexity.DTree I A (I → Option A)
  | [], cache => .leaf cache
  | x :: L, cache =>
    .node x fun a ↦ queryFinsetTree L (fun y ↦ if y = x then some a else cache y)

/-- Definitional equality for `Papers.arxiv_1907_07367.queryFinsetTree`. -/
lemma queryFinsetTree_def {I A : Type*} [DecidableEq I] (L : List I) (cache : I → Option A) :
    queryFinsetTree L cache =
      match L with
      | [] => .leaf cache
      | x :: tl =>
        .node x fun a ↦ queryFinsetTree tl (fun y ↦ if y = x then some a else cache y) := by
  cases L <;> rfl

/-- Querying the empty list returns `cache` unchanged at a leaf. -/
@[simp, grind =]
lemma queryFinsetTree_nil {I A : Type*} [DecidableEq I] (cache : I → Option A) :
    queryFinsetTree ([] : List I) cache = .leaf cache := by
  rfl

/-- Querying `x :: L` issues a query at `x`, updates `cache` at `x`, and continues on `L`. -/
@[simp, grind =]
lemma queryFinsetTree_cons {I A : Type*} [DecidableEq I] (x : I) (L : List I)
    (cache : I → Option A) :
    queryFinsetTree (x :: L) cache =
      .node x fun a ↦ queryFinsetTree L (fun y ↦ if y = x then some a else cache y) := by
  rfl

/-- Pointwise evaluation of `Papers.arxiv_1907_07367.queryFinsetTree`: every index `y ∈ L` is
set to `some (f y)`, while all other indices preserve their previous `cache` value. -/
@[simp, grind =]
lemma eval_queryFinsetTree_apply {I A : Type*} [DecidableEq I] (L : List I)
    (cache : I → Option A) (f : I → A) (y : I) :
    (queryFinsetTree L cache).eval f y = if y ∈ L then some (f y) else cache y := by
  induction L generalizing cache with
  | nil =>
    rw [queryFinsetTree_nil, QueryComplexity.DTree.eval_leaf]
    simp
  | cons x tl ih =>
    rw [queryFinsetTree_cons, QueryComplexity.DTree.eval_node, ih]
    by_cases htl : y ∈ tl
    · have hx : y ∈ x :: tl := List.mem_cons_of_mem x htl
      simp [htl, hx]
    · by_cases hyx : y = x
      · subst hyx
        simp [htl]
      · have hx : y ∉ x :: tl := by
          rw [List.mem_cons]
          rintro (rfl | hmem)
          · exact hyx rfl
          · exact htl hmem
        simp [htl, hyx, hx]

/-- The path query cost of `Papers.arxiv_1907_07367.queryFinsetTree` on any oracle equals
`L.length`. -/
@[simp, grind =]
lemma cost_queryFinsetTree {I A : Type*} [DecidableEq I] (L : List I)
    (cache : I → Option A) (f : I → A) :
    (queryFinsetTree L cache).cost f = L.length := by
  induction L generalizing cache with
  | nil =>
    rw [queryFinsetTree_nil, QueryComplexity.DTree.cost_leaf, List.length_nil]
  | cons x tl ih =>
    rw [queryFinsetTree_cons, QueryComplexity.DTree.cost_node, ih, List.length_cons, Nat.add_comm]

/-- A partial cache `cache : (Fin n → ZMod p) → Option X` is valid on `U` with respect to
$f : \mathbb{F}_p^n \to X$ if `cache x = some (f x)` for every $x \in U$. -/
@[expose] def CacheValid {p n : ℕ} {X : Type*} (f : (Fin n → ZMod p) → X)
    (cache : (Fin n → ZMod p) → Option X) (U : Set (Fin n → ZMod p)) : Prop :=
  ∀ x ∈ U, cache x = some (f x)

/-- Definitional equality for `Papers.arxiv_1907_07367.CacheValid`. -/
lemma cacheValid_def {p n : ℕ} {X : Type*} (f : (Fin n → ZMod p) → X)
    (cache : (Fin n → ZMod p) → Option X) (U : Set (Fin n → ZMod p)) :
    CacheValid f cache U = ∀ x ∈ U, cache x = some (f x) :=
  rfl

/-- Unfolding characterization of `Papers.arxiv_1907_07367.CacheValid`. -/
lemma cacheValid_iff {p n : ℕ} {X : Type*} {f : (Fin n → ZMod p) → X}
    {cache : (Fin n → ZMod p) → Option X} {U : Set (Fin n → ZMod p)} :
    CacheValid f cache U ↔ ∀ x ∈ U, cache x = some (f x) :=
  Iff.rfl

/-- Cache validity is monotone with respect to subset inclusion. -/
lemma CacheValid.mono {p n : ℕ} {X : Type*} {f : (Fin n → ZMod p) → X}
    {cache : (Fin n → ZMod p) → Option X} {U V : Set (Fin n → ZMod p)}
    (h : CacheValid f cache V) (hUV : U ⊆ V) :
    CacheValid f cache U :=
  fun x hx ↦ h x (hUV hx)

/-- Evaluating `cache` at a point `x ∈ U` under `Papers.arxiv_1907_07367.CacheValid` returns
`some (f x)`. -/
lemma CacheValid.apply {p n : ℕ} {X : Type*} {f : (Fin n → ZMod p) → X}
    {cache : (Fin n → ZMod p) → Option X} {U : Set (Fin n → ZMod p)}
    (h : CacheValid f cache U) {x : Fin n → ZMod p} (hx : x ∈ U) :
    cache x = some (f x) :=
  h x hx

/-- Updating a valid cache at a single point `u` with `f u` extends validity to `insert u U`. -/
lemma cacheValid_insert {p n : ℕ} {X : Type*} {f : (Fin n → ZMod p) → X}
    {cache : (Fin n → ZMod p) → Option X} {U : Set (Fin n → ZMod p)}
    (h : CacheValid f cache U) (u : Fin n → ZMod p) :
    CacheValid f (fun y ↦ if y = u then some (f u) else cache y) (insert u U) := by
  intro y hy
  rcases Set.mem_insert_iff.mp hy with rfl | hyU
  · simp
  · by_cases hyu : y = u
    · subst hyu
      simp
    · simp [hyu, h.apply hyU]

/-- Running `Papers.arxiv_1907_07367.queryFinsetTree` on `L` preserves cache validity on `U`
and extends it to all elements of `L`. -/
lemma cacheValid_queryFinsetTree {p n : ℕ} {X : Type*} {f : (Fin n → ZMod p) → X}
    {cache : (Fin n → ZMod p) → Option X} {U : Set (Fin n → ZMod p)}
    (h : CacheValid f cache U) (L : List (Fin n → ZMod p)) :
    CacheValid f ((queryFinsetTree L cache).eval f) (U ∪ {x | x ∈ L}) := by
  intro y hy
  rw [eval_queryFinsetTree_apply]
  rcases hy with hyU | hyL
  · by_cases hmem : y ∈ L
    · simp [hmem]
    · simp [hmem, h.apply hyU]
  · rw [Set.mem_ofPred_eq] at hyL
    simp [hyL]

end DTreeCombinators

section FindGroupAlgorithm

/-- Canonical choice of an element $u \notin V$ in $\mathbb{F}_p^n$ whenever such an element
exists, returning `none` if $V = \top$. -/
noncomputable def pickFreshVec {p n : ℕ} [Fact p.Prime]
    (V : Submodule (ZMod p) (Fin n → ZMod p)) : Option (Fin n → ZMod p) := by
  classical
  exact if h : ∃ u : Fin n → ZMod p, u ∉ V then some (Classical.choose h) else none

/-- Definitional equality for `Papers.arxiv_1907_07367.pickFreshVec`. -/
lemma pickFreshVec_def {p n : ℕ} [Fact p.Prime]
    (V : Submodule (ZMod p) (Fin n → ZMod p)) :
    pickFreshVec V =
      (by
        classical
        exact if h : ∃ u : Fin n → ZMod p, u ∉ V
          then some (Classical.choose h) else none) := by
  rfl

private lemma pickFreshVec_eq_some {p n : ℕ} [Fact p.Prime]
    {V : Submodule (ZMod p) (Fin n → ZMod p)} (hV : Module.finrank (ZMod p) V < n) :
    ∃ u, pickFreshVec V = some u ∧ u ∉ V := by
  classical
  have hex : ∃ u : Fin n → ZMod p, u ∉ V := by
    by_contra! hAll
    have htop : V = ⊤ := eq_top_iff.mpr fun u _ ↦ hAll u
    have hrank : Module.finrank (ZMod p) V = n := by
      rw [htop, finrank_top, Module.finrank_fin_fun]
    omega
  refine ⟨Classical.choose hex, ?_, Classical.choose_spec hex⟩
  rw [pickFreshVec_def]
  simp [hex]

/-- Canonical choice of a cached element $b \in B'$ colliding with answer `ans`, if any exists. -/
noncomputable def findInnerCollision {p n : ℕ} [Fact p.Prime] {X : Type*}
    (B' : Submodule (ZMod p) (Fin n → ZMod p))
    (cache : (Fin n → ZMod p) → Option X) (ans : X) : Option (Fin n → ZMod p) := by
  classical
  exact if h : ∃ b ∈ B', cache b = some ans then some (Classical.choose h) else none

/-- Definitional equality for `Papers.arxiv_1907_07367.findInnerCollision`. -/
lemma findInnerCollision_def {p n : ℕ} [Fact p.Prime] {X : Type*}
    (B' : Submodule (ZMod p) (Fin n → ZMod p))
    (cache : (Fin n → ZMod p) → Option X) (ans : X) :
    findInnerCollision B' cache ans =
      (by
        classical
        exact if h : ∃ b ∈ B', cache b = some ans
          then some (Classical.choose h) else none) := by
  rfl

private lemma findInnerCollision_cases {p n : ℕ} [Fact p.Prime] {X : Type*}
    (B' : Submodule (ZMod p) (Fin n → ZMod p))
    (cache : (Fin n → ZMod p) → Option X) (ans : X) :
    (findInnerCollision B' cache ans = none ∧ ∀ b ∈ B', cache b ≠ some ans) ∨
      ∃ b ∈ B', cache b = some ans ∧ findInnerCollision B' cache ans = some b := by
  classical
  rw [findInnerCollision_def]
  by_cases h : ∃ b ∈ B', cache b = some ans
  · right
    obtain ⟨hb1, hb2⟩ := Classical.choose_spec h
    exact ⟨Classical.choose h, hb1, hb2, by simp only [h, ↓reduceDIte]⟩
  · left
    have hnot : ∀ b ∈ B', cache b ≠ some ans := by simpa using h
    exact ⟨by simp only [h, ↓reduceDIte], hnot⟩

/-- The finite set of elements in $(B' \sqcup (\mathbb{F}_p \cdot u)) \setminus (\{u\} \cup B')$
that remain to be queried after querying $u$ with $B'$ already cached. -/
noncomputable def outerToQuery {p n : ℕ} [Fact p.Prime]
    (B' : Submodule (ZMod p) (Fin n → ZMod p)) (u : Fin n → ZMod p) :
    Finset (Fin n → ZMod p) := by
  classical
  exact Finset.univ.filter (· ∈ B' ⊔ (ZMod p ∙ u)) \
    insert u (Finset.univ.filter (· ∈ B'))

/-- Definitional equality for `Papers.arxiv_1907_07367.outerToQuery`. -/
lemma outerToQuery_def {p n : ℕ} [Fact p.Prime]
    (B' : Submodule (ZMod p) (Fin n → ZMod p)) (u : Fin n → ZMod p) :
    outerToQuery B' u =
      (by
        classical
        exact Finset.univ.filter (· ∈ B' ⊔ (ZMod p ∙ u)) \
          insert u (Finset.univ.filter (· ∈ B'))) := by
  rfl

private lemma mem_outerToQuery_iff {p n : ℕ} [Fact p.Prime]
    {B' : Submodule (ZMod p) (Fin n → ZMod p)} {u x : Fin n → ZMod p} :
    x ∈ outerToQuery B' u ↔ x ∈ B' ⊔ (ZMod p ∙ u) ∧ x ≠ u ∧ x ∉ B' := by
  classical
  rw [outerToQuery_def, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_insert,
    Finset.mem_filter]
  simp [not_or]

private lemma card_outerToQuery {p n d : ℕ} [Fact p.Prime]
    {B' : Submodule (ZMod p) (Fin n → ZMod p)} (hB' : Module.finrank (ZMod p) B' = d)
    {u : Fin n → ZMod p} (hu : u ∉ B') :
    (outerToQuery B' u).card = p ^ (d + 1) - p ^ d - 1 := by
  classical
  have hBnew_rank : Module.finrank (ZMod p) ↥(B' ⊔ (ZMod p ∙ u)) = d + 1 := by
    rw [Submodule.finrank_sup_span_singleton hu, hB']
  have hcard_V : ∀ V : Submodule (ZMod p) (Fin n → ZMod p),
      (Finset.univ.filter (· ∈ V)).card = p ^ Module.finrank (ZMod p) V := by
    intro V
    have _ : Fintype V := Fintype.ofFinite V
    rw [← Fintype.card_subtype, card_submodule]
  have hsub : insert u (Finset.univ.filter (· ∈ B')) ⊆
      Finset.univ.filter (· ∈ B' ⊔ (ZMod p ∙ u)) := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_filter] at hx
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases hx with hxu | ⟨-, hxB'⟩
    · rw [hxu]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self u)
    · exact Submodule.mem_sup_left hxB'
  have hu_notMem : u ∉ Finset.univ.filter (· ∈ B') := by
    simpa using hu
  rw [outerToQuery_def, Finset.card_sdiff_of_subset hsub, Finset.card_insert_of_notMem hu_notMem,
    hcard_V, hcard_V, hBnew_rank, hB']
  omega

/-- Canonical choice of a nonzero collision difference $a - b$ between $a \in A$ and
$b \in B_{\mathrm{new}} \setminus \{0\}$ from cached evaluations, if any exists. -/
noncomputable def findOuterCollision {p n : ℕ} [Fact p.Prime] {X : Type*}
    (A B_new : Submodule (ZMod p) (Fin n → ZMod p))
    (cache : (Fin n → ZMod p) → Option X) : Option (Fin n → ZMod p) := by
  classical
  exact
    if h : ∃ a ∈ A, ∃ b ∈ B_new, b ≠ 0 ∧ cache a = cache b then
      some (Classical.choose h - Classical.choose (Classical.choose_spec h).2)
    else none

/-- Definitional equality for `Papers.arxiv_1907_07367.findOuterCollision`. -/
lemma findOuterCollision_def {p n : ℕ} [Fact p.Prime] {X : Type*}
    (A B_new : Submodule (ZMod p) (Fin n → ZMod p))
    (cache : (Fin n → ZMod p) → Option X) :
    findOuterCollision A B_new cache =
      (by
        classical
        exact
          if h : ∃ a ∈ A, ∃ b ∈ B_new, b ≠ 0 ∧ cache a = cache b then
            some (Classical.choose h - Classical.choose (Classical.choose_spec h).2)
          else none) := by
  rfl

private lemma findOuterCollision_cases {p n : ℕ} [Fact p.Prime] {X : Type*}
    (A B_new : Submodule (ZMod p) (Fin n → ZMod p))
    (cache : (Fin n → ZMod p) → Option X) :
    (findOuterCollision A B_new cache = none ∧
        ∀ a ∈ A, ∀ b ∈ B_new, b ≠ 0 → cache a ≠ cache b) ∨
      ∃ a ∈ A, ∃ b ∈ B_new, b ≠ 0 ∧ cache a = cache b ∧
        findOuterCollision A B_new cache = some (a - b) := by
  classical
  rw [findOuterCollision_def]
  by_cases h : ∃ a ∈ A, ∃ b ∈ B_new, b ≠ 0 ∧ cache a = cache b
  · right
    have ha := Classical.choose_spec h
    have hb := Classical.choose_spec ha.2
    exact ⟨Classical.choose h, ha.1, Classical.choose ha.2, hb.1, hb.2.1, hb.2.2,
      by simp only [h, ↓reduceDIte]⟩
  · left
    have hnot : ∀ a ∈ A, ∀ b ∈ B_new, b ≠ 0 → cache a ≠ cache b := by simpa using h
    exact ⟨by simp only [h, ↓reduceDIte], hnot⟩

/-- Inner repeat loop of the subgroup-finding subroutine: given subspaces $A, B', S'$, cached
evaluations on $A \cup B'$, and remaining rank budget `fuel`, repeatedly queries elements
$u \notin S' \sqcup A \sqcup B'$ and expands $S'$ whenever $u$ collides with an element of $B'$,
exiting with $(u, S_{\mathrm{mid}}, \mathrm{cache}_u)$. -/
noncomputable def findGroupInnerLoop (p n : ℕ) [Fact p.Prime] (X : Type*)
    (A B' S' : Submodule (ZMod p) (Fin n → ZMod p))
    (cache : (Fin n → ZMod p) → Option X) :
    ℕ → QueryComplexity.DTree (Fin n → ZMod p) X
      ((Fin n → ZMod p) × Submodule (ZMod p) (Fin n → ZMod p) ×
        ((Fin n → ZMod p) → Option X))
  | 0 =>
    match pickFreshVec (S' ⊔ A ⊔ B') with
    | none => .leaf (0, S', cache)
    | some u =>
      .node u fun ans_u ↦
        .leaf (u, S', fun y ↦ if y = u then some ans_u else cache y)
  | fuel' + 1 =>
    match pickFreshVec (S' ⊔ A ⊔ B') with
    | none => .leaf (0, S', cache)
    | some u =>
      .node u fun ans_u ↦
        let cache₁ : (Fin n → ZMod p) → Option X :=
          fun y ↦ if y = u then some ans_u else cache y
        match findInnerCollision B' cache ans_u with
        | none => .leaf (u, S', cache₁)
        | some b =>
          findGroupInnerLoop p n X A B' (S' ⊔ (ZMod p ∙ (b - u))) cache₁ fuel'

/-- Definitional unfolding of `Papers.arxiv_1907_07367.findGroupInnerLoop` at `0`. -/
lemma findGroupInnerLoop_zero (p n : ℕ) [Fact p.Prime] (X : Type*)
    (A B' S' : Submodule (ZMod p) (Fin n → ZMod p))
    (cache : (Fin n → ZMod p) → Option X) :
    findGroupInnerLoop p n X A B' S' cache 0 =
      match pickFreshVec (S' ⊔ A ⊔ B') with
      | none => .leaf (0, S', cache)
      | some u =>
        .node u fun ans_u ↦
          .leaf (u, S', fun y ↦ if y = u then some ans_u else cache y) := by
  rfl

/-- Definitional unfolding of `Papers.arxiv_1907_07367.findGroupInnerLoop` at `fuel' + 1`. -/
lemma findGroupInnerLoop_succ (p n : ℕ) [Fact p.Prime] (X : Type*)
    (A B' S' : Submodule (ZMod p) (Fin n → ZMod p))
    (cache : (Fin n → ZMod p) → Option X) (fuel' : ℕ) :
    findGroupInnerLoop p n X A B' S' cache (fuel' + 1) =
      match pickFreshVec (S' ⊔ A ⊔ B') with
      | none => .leaf (0, S', cache)
      | some u =>
        .node u fun ans_u ↦
          let cache₁ : (Fin n → ZMod p) → Option X :=
            fun y ↦ if y = u then some ans_u else cache y
          match findInnerCollision B' cache ans_u with
          | none => .leaf (u, S', cache₁)
          | some b =>
            findGroupInnerLoop p n X A B' (S' ⊔ (ZMod p ∙ (b - u))) cache₁ fuel' := by
  rfl

/-- Outer repeat loop of the subgroup-finding subroutine: runs
`Papers.arxiv_1907_07367.findGroupInnerLoop` to obtain $u$, queries the remaining elements of
$B' \sqcup (\mathbb{F}_p \cdot u)$, and either returns
$(B' \sqcup (\mathbb{F}_p \cdot u), S_{\mathrm{mid}}, \mathrm{cache}_B)$ or expands
$S_{\mathrm{mid}}$ by a collision between $A$ and
$(B' \sqcup (\mathbb{F}_p \cdot u)) \setminus \{0\}$ and repeats. -/
noncomputable def findGroupOuterLoop (p n k : ℕ) [Fact p.Prime] (X : Type*)
    (A B' S' : Submodule (ZMod p) (Fin n → ZMod p))
    (cache : (Fin n → ZMod p) → Option X) (fuel : ℕ) :
    QueryComplexity.DTree (Fin n → ZMod p) X
      (Submodule (ZMod p) (Fin n → ZMod p) × Submodule (ZMod p) (Fin n → ZMod p) ×
        ((Fin n → ZMod p) → Option X)) :=
  dtreeBind (findGroupInnerLoop p n X A B' S' cache fuel) fun (u, S_mid, cache_u) ↦
    let B_new : Submodule (ZMod p) (Fin n → ZMod p) := B' ⊔ (ZMod p ∙ u)
    dtreeBind (queryFinsetTree (outerToQuery B' u).toList cache_u) fun cache_B ↦
      match fuel with
      | 0 => .leaf (B_new, S_mid, cache_B)
      | fuel' + 1 =>
        match findOuterCollision A B_new cache_B with
        | none => .leaf (B_new, S_mid, cache_B)
        | some diff =>
          let S'' := S_mid ⊔ (ZMod p ∙ diff)
          findGroupOuterLoop p n k X A B' S'' cache_B
            (min (k - Module.finrank (ZMod p) S'') fuel')
termination_by fuel
decreasing_by exact Nat.lt_succ_of_le (Nat.min_le_right _ _)

/-- Definitional unfolding of `Papers.arxiv_1907_07367.findGroupOuterLoop`. -/
lemma findGroupOuterLoop_def (p n k : ℕ) [Fact p.Prime] (X : Type*)
    (A B' S' : Submodule (ZMod p) (Fin n → ZMod p))
    (cache : (Fin n → ZMod p) → Option X) (fuel : ℕ) :
    findGroupOuterLoop p n k X A B' S' cache fuel =
      dtreeBind (findGroupInnerLoop p n X A B' S' cache fuel) fun (u, S_mid, cache_u) ↦
        let B_new : Submodule (ZMod p) (Fin n → ZMod p) := B' ⊔ (ZMod p ∙ u)
        dtreeBind (queryFinsetTree (outerToQuery B' u).toList cache_u) fun cache_B ↦
          match fuel with
          | 0 => .leaf (B_new, S_mid, cache_B)
          | fuel' + 1 =>
            match findOuterCollision A B_new cache_B with
            | none => .leaf (B_new, S_mid, cache_B)
            | some diff =>
              let S'' := S_mid ⊔ (ZMod p ∙ diff)
              findGroupOuterLoop p n k X A B' S'' cache_B
                (min (k - Module.finrank (ZMod p) S'') fuel') := by
  rw [findGroupOuterLoop]
  dsimp +zetaHave only
  rfl

/-- Recursive adaptive decision tree implementing the subgroup-finding subroutine: given
rank-$d$ target, subspace $A$ disjoint from $S$, known subgroup $S_1 \le S$, and cached oracle
values on $A \cup \{0\}$, produces $(B, S_2, \mathrm{cache}_{\mathrm{out}})$ with
$\dim B = d$, $A \sqcap B = \bot$, $(A \sqcup B) \sqcap S = \bot$, and $S_1 \le S_2 \le S$. -/
noncomputable def findGroupTree (p n k : ℕ) [Fact p.Prime] (X : Type*)
    (A S₁ : Submodule (ZMod p) (Fin n → ZMod p))
    (cache : (Fin n → ZMod p) → Option X) (d : ℕ) :
    QueryComplexity.DTree (Fin n → ZMod p) X
      (Submodule (ZMod p) (Fin n → ZMod p) × Submodule (ZMod p) (Fin n → ZMod p) ×
        ((Fin n → ZMod p) → Option X)) :=
  match d with
  | 0 => .leaf (⊥, S₁, cache)
  | d' + 1 =>
    dtreeBind (findGroupTree p n k X A S₁ cache d') fun (B', S', cache') ↦
      findGroupOuterLoop p n k X A B' S' cache' (k - Module.finrank (ZMod p) S')

/-- Definitional equality for `Papers.arxiv_1907_07367.findGroupTree`. -/
lemma findGroupTree_def (p n k : ℕ) [Fact p.Prime] (X : Type*)
    (A S₁ : Submodule (ZMod p) (Fin n → ZMod p))
    (cache : (Fin n → ZMod p) → Option X) (d : ℕ) :
    findGroupTree p n k X A S₁ cache d =
      match d with
      | 0 => .leaf (⊥, S₁, cache)
      | d' + 1 =>
        dtreeBind (findGroupTree p n k X A S₁ cache d') fun (B', S', cache') ↦
          findGroupOuterLoop p n k X A B' S' cache' (k - Module.finrank (ZMod p) S') := by
  cases d <;> rfl

/-- Base case `d = 0` of `Papers.arxiv_1907_07367.findGroupTree`. -/
@[simp, grind =]
lemma findGroupTree_zero (p n k : ℕ) [Fact p.Prime] (X : Type*)
    (A S₁ : Submodule (ZMod p) (Fin n → ZMod p))
    (cache : (Fin n → ZMod p) → Option X) :
    findGroupTree p n k X A S₁ cache 0 = .leaf (⊥, S₁, cache) := by
  rfl

/-- Recursive step `d' + 1` of `Papers.arxiv_1907_07367.findGroupTree`. -/
@[simp, grind =]
lemma findGroupTree_succ (p n k : ℕ) [Fact p.Prime] (X : Type*)
    (A S₁ : Submodule (ZMod p) (Fin n → ZMod p))
    (cache : (Fin n → ZMod p) → Option X) (d' : ℕ) :
    findGroupTree p n k X A S₁ cache (d' + 1) =
      dtreeBind (findGroupTree p n k X A S₁ cache d') fun (B', S', cache') ↦
        findGroupOuterLoop p n k X A B' S' cache' (k - Module.finrank (ZMod p) S') := by
  rfl

end FindGroupAlgorithm

section VerificationAndComplexity

private lemma finrank_fst_congr {p n : ℕ} [Fact p.Prime] {α : Type*}
    {x y : Submodule (ZMod p) (Fin n → ZMod p) × α} (h : x = y) :
    Module.finrank (ZMod p) x.1 = Module.finrank (ZMod p) y.1 := by
  subst h
  rfl

private lemma finrank_snd_fst_congr {p n : ℕ} [Fact p.Prime] {α β : Type*}
    {x y : α × Submodule (ZMod p) (Fin n → ZMod p) × β} (h : x = y) :
    Module.finrank (ZMod p) x.2.1 = Module.finrank (ZMod p) y.2.1 := by
  subst h
  rfl

private lemma notMem_of_collision_inner {p n : ℕ} [Fact p.Prime] {X : Type*}
    {S S' A B' : Submodule (ZMod p) (Fin n → ZMod p)} {f : (Fin n → ZMod p) → X}
    (hf : ∀ x y, f x = f y ↔ x - y ∈ S) {u b : Fin n → ZMod p}
    (hu : u ∉ S' ⊔ A ⊔ B') (hb : b ∈ B') (hfb : f b = f u) :
    b - u ∈ S ∧ b - u ∉ S' := by
  have hS : b - u ∈ S := (hf b u).mp hfb
  refine ⟨hS, fun hS' ↦ hu ?_⟩
  have hu_eq : u = b - (b - u) := by abel
  rw [hu_eq]
  exact Submodule.sub_mem _ (Submodule.mem_sup_right hb)
    (Submodule.mem_sup_left (Submodule.mem_sup_left hS'))

private lemma findGroupInnerLoop_spec {p n k d : ℕ} [Fact p.Prime] {X : Type*}
    {S A B' S' : Submodule (ZMod p) (Fin n → ZMod p)} {f : (Fin n → ZMod p) → X}
    {cache : (Fin n → ZMod p) → Option X} {fuel : ℕ}
    (hf : IsGSPFunction p n k S f) (hS' : S' ≤ S)
    (hB'_rank : Module.finrank (ZMod p) B' = d)
    (hdim : Module.finrank (ZMod p) A + (d + 1) ≤ n - k) (hk : k ≤ n)
    (hcache : CacheValid f cache ((A : Set (Fin n → ZMod p)) ∪ (B' : Set (Fin n → ZMod p))))
    (hfuel : fuel = k - Module.finrank (ZMod p) S') :
    let res := (findGroupInnerLoop p n X A B' S' cache fuel).eval f
    S' ≤ res.2.1 ∧ res.2.1 ≤ S ∧ res.1 ∉ res.2.1 ⊔ A ⊔ B' ∧
      (∀ b ∈ B', f b ≠ f res.1) ∧
      CacheValid f res.2.2 (insert res.1 ((A : Set _) ∪ (B' : Set _))) ∧
      (findGroupInnerLoop p n X A B' S' cache fuel).cost f =
        1 + (Module.finrank (ZMod p) res.2.1 - Module.finrank (ZMod p) S') := by
  induction fuel generalizing S' cache with
  | zero =>
    have hrank_S' : Module.finrank (ZMod p) S' = k := by
      have hle : Module.finrank (ZMod p) S' ≤ k := by
        simpa only [hf.finrank_eq] using Submodule.finrank_mono hS'
      omega
    have hS'_eq : S' = S := Submodule.eq_of_le_of_finrank_eq hS' (hrank_S'.trans hf.finrank_eq.symm)
    have hlt_n : Module.finrank (ZMod p) ↥(S' ⊔ A ⊔ B') < n := by
      calc Module.finrank (ZMod p) ↥(S' ⊔ A ⊔ B')
          ≤ Module.finrank (ZMod p) ↥(S' ⊔ A) + Module.finrank (ZMod p) B' :=
            Submodule.finrank_add_le_finrank_add_finrank _ _
        _ ≤ (Module.finrank (ZMod p) S' + Module.finrank (ZMod p) A) + Module.finrank (ZMod p) B' :=
            Nat.add_le_add_right (Submodule.finrank_add_le_finrank_add_finrank _ _) _
        _ < n := by rw [hrank_S', hB'_rank]; omega
    obtain ⟨u, hu_pick, hu⟩ := pickFreshVec_eq_some hlt_n
    have heval : (findGroupInnerLoop p n X A B' S' cache 0).eval f =
        (u, S', fun y ↦ if y = u then some (f u) else cache y) := by
      rw [findGroupInnerLoop_zero, hu_pick]
      rfl
    have hcost : (findGroupInnerLoop p n X A B' S' cache 0).cost f = 1 := by
      rw [findGroupInnerLoop_zero, hu_pick]
      rfl
    dsimp only
    rw [finrank_snd_fst_congr heval, heval, hcost]
    refine ⟨le_rfl, hS', hu, ?_, cacheValid_insert hcache u, ?_⟩
    · intro b hb hfb
      have hbu : b - u ∈ S := (hf.eq_iff b u).mp hfb
      have hu_eq : u = b - (b - u) := by abel
      apply hu
      rw [hu_eq, hS'_eq]
      exact Submodule.sub_mem _ (Submodule.mem_sup_right hb)
        (Submodule.mem_sup_left (Submodule.mem_sup_left hbu))
    · simp
  | succ fuel' ih =>
    have hlt_n : Module.finrank (ZMod p) ↥(S' ⊔ A ⊔ B') < n := by
      have hle : Module.finrank (ZMod p) S' ≤ k := by
        simpa only [hf.finrank_eq] using Submodule.finrank_mono hS'
      calc Module.finrank (ZMod p) ↥(S' ⊔ A ⊔ B')
          ≤ Module.finrank (ZMod p) ↥(S' ⊔ A) + Module.finrank (ZMod p) B' :=
            Submodule.finrank_add_le_finrank_add_finrank _ _
        _ ≤ (Module.finrank (ZMod p) S' + Module.finrank (ZMod p) A) + Module.finrank (ZMod p) B' :=
            Nat.add_le_add_right (Submodule.finrank_add_le_finrank_add_finrank _ _) _
        _ < n := by rw [hB'_rank]; omega
    obtain ⟨u, hu_pick, hu⟩ := pickFreshVec_eq_some hlt_n
    rcases findInnerCollision_cases B' cache (f u) with
      ⟨hnone, hno_col⟩ | ⟨b, hb, hcb_eq, hsome⟩
    · have heval : (findGroupInnerLoop p n X A B' S' cache (fuel' + 1)).eval f =
          (u, S', fun y ↦ if y = u then some (f u) else cache y) := by
        rw [findGroupInnerLoop_succ, hu_pick]
        dsimp only [QueryComplexity.DTree.eval_node]
        rw [hnone]
        rfl
      have hcost : (findGroupInnerLoop p n X A B' S' cache (fuel' + 1)).cost f = 1 := by
        rw [findGroupInnerLoop_succ, hu_pick]
        dsimp only [QueryComplexity.DTree.cost_node]
        rw [hnone]
        rfl
      dsimp only
      rw [finrank_snd_fst_congr heval, heval, hcost]
      refine ⟨le_rfl, hS', hu, ?_, cacheValid_insert hcache u, ?_⟩
      · intro b hb hfb
        have hcb : cache b = some (f b) := hcache.apply (Or.inr hb)
        have hne := hno_col b hb
        rw [hcb] at hne
        exact hne (congrArg some hfb)
      · simp
    · have hfb : f b = f u := by
        have hcb : cache b = some (f b) := hcache.apply (Or.inr hb)
        rw [hcb] at hcb_eq
        exact Option.some.inj hcb_eq
      obtain ⟨hbu_S, hbu_not⟩ := notMem_of_collision_inner hf.2 hu hb hfb
      let S'' := S' ⊔ (ZMod p ∙ (b - u))
      have hS''_le : S'' ≤ S :=
        sup_le hS' (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hbu_S))
      have hS''_rank : Module.finrank (ZMod p) S'' = Module.finrank (ZMod p) S' + 1 :=
        Submodule.finrank_sup_span_singleton hbu_not
      have hS''_le_k : Module.finrank (ZMod p) S'' ≤ k := by
        simpa only [hf.finrank_eq] using Submodule.finrank_mono hS''_le
      have hfuel' : fuel' = k - Module.finrank (ZMod p) S'' := by omega
      have hcache₁ : CacheValid f (fun y ↦ if y = u then some (f u) else cache y)
          ((A : Set _) ∪ (B' : Set _)) :=
        (cacheValid_insert hcache u).mono (Set.subset_insert u _)
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih hS''_le hcache₁ hfuel'
      have heval : (findGroupInnerLoop p n X A B' S' cache (fuel' + 1)).eval f =
          (findGroupInnerLoop p n X A B' S''
            (fun y ↦ if y = u then some (f u) else cache y) fuel').eval f := by
        rw [findGroupInnerLoop_succ, hu_pick]
        dsimp only [QueryComplexity.DTree.eval_node]
        rw [hsome]
      have hcost : (findGroupInnerLoop p n X A B' S' cache (fuel' + 1)).cost f =
          1 + (findGroupInnerLoop p n X A B' S''
            (fun y ↦ if y = u then some (f u) else cache y) fuel').cost f := by
        rw [findGroupInnerLoop_succ, hu_pick]
        dsimp only [QueryComplexity.DTree.cost_node]
        rw [hsome]
      dsimp only
      rw [finrank_snd_fst_congr heval, heval, hcost]
      have hrank_le : Module.finrank (ZMod p) S'' ≤
          Module.finrank (ZMod p)
            ((findGroupInnerLoop p n X A B' S''
              (fun y ↦ if y = u then some (f u) else cache y) fuel').eval f).2.1 :=
        Submodule.finrank_mono h1
      refine ⟨le_trans le_sup_left h1, h2, h3, h4, h5, ?_⟩
      rw [h6, hS''_rank]
      omega

private lemma outer_bot_disjoint_of_inner {p n : ℕ} [Fact p.Prime] {X : Type*}
    {S B' : Submodule (ZMod p) (Fin n → ZMod p)} {f : (Fin n → ZMod p) → X}
    (hf : ∀ x y, f x = f y ↔ x - y ∈ S) (hBS : B' ⊓ S = ⊥) {u : Fin n → ZMod p}
    (huB' : u ∉ B') (hno : ∀ b ∈ B', f b ≠ f u) :
    (B' ⊔ (ZMod p ∙ u)) ⊓ S = ⊥ := by
  rw [fact_join hBS huB', Set.eq_empty_iff_forall_notMem]
  intro x ⟨hxcos, hxS⟩
  rw [mem_coset_iff] at hxcos
  have hneg : u - x ∈ B' := by
    simpa only [neg_sub] using B'.neg_mem hxcos
  have heq : f (u - x) = f u := by
    rw [hf]
    simpa only [sub_sub_cancel_left] using S.neg_mem hxS
  exact hno (u - x) hneg heq

private lemma outer_disjoint_of_no_col {p n : ℕ} [Fact p.Prime]
    {S A B_new : Submodule (ZMod p) (Fin n → ZMod p)} (hAS : A ⊓ S = ⊥)
    (hno : ∀ a ∈ A, ∀ b ∈ B_new, b ≠ 0 → a - b ∉ S) :
    (A ⊔ B_new) ⊓ S = ⊥ := by
  rw [eq_bot_iff]
  intro x ⟨hxAB, hxS⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hxAB
  by_cases hb0 : b = 0
  · subst hb0
    rw [add_zero] at hxS ⊢
    have hmem : a ∈ A ⊓ S := ⟨ha, hxS⟩
    rwa [hAS] at hmem
  · have hneg : -b ≠ 0 := neg_ne_zero.mpr hb0
    have hcontra : a - (-b) ∉ S := hno a ha (-b) (B_new.neg_mem hb) hneg
    rw [sub_neg_eq_add] at hcontra
    exact False.elim (hcontra hxS)

private lemma outer_notMem_of_collision {p n : ℕ} [Fact p.Prime] {X : Type*}
    {S S_mid A B' : Submodule (ZMod p) (Fin n → ZMod p)} {f : (Fin n → ZMod p) → X}
    (hf : ∀ x y, f x = f y ↔ x - y ∈ S) (hAB' : A ⊓ B' = ⊥) (hAB'S : (A ⊔ B') ⊓ S = ⊥)
    {u a b : Fin n → ZMod p} (hu : u ∉ S_mid ⊔ A ⊔ B') (ha : a ∈ A)
    (hb : b ∈ B' ⊔ (ZMod p ∙ u)) (hb0 : b ≠ 0) (hfab : f a = f b) :
    a - b ∈ S ∧ a - b ∉ S_mid := by
  have hS : a - b ∈ S := (hf a b).mp hfab
  refine ⟨hS, fun hS_mid ↦ ?_⟩
  rw [Submodule.mem_sup] at hb
  obtain ⟨b', hb', w, hw, rfl⟩ := hb
  rw [Submodule.mem_span_singleton] at hw
  obtain ⟨α, rfl⟩ := hw
  by_cases hα : α = 0
  · subst hα
    simp only [zero_smul, add_zero] at hb0 hS
    have hmem : a - b' ∈ (A ⊔ B') ⊓ S :=
      ⟨Submodule.sub_mem _ (Submodule.mem_sup_left ha) (Submodule.mem_sup_right hb'), hS⟩
    rw [hAB'S] at hmem
    have heq : a = b' := sub_eq_zero.mp ((Submodule.mem_bot (ZMod p)).mp hmem)
    have hb'_A : b' ∈ A ⊓ B' := ⟨heq ▸ ha, hb'⟩
    rw [hAB'] at hb'_A
    exact hb0 ((Submodule.mem_bot (ZMod p)).mp hb'_A)
  · have hα_u : α • u ∈ S_mid ⊔ A ⊔ B' := by
      have heq : α • u = a - b' - (a - (b' + α • u)) := by abel
      rw [heq]
      exact Submodule.sub_mem _
        (Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.mem_sup_right ha))
          (Submodule.mem_sup_right hb'))
        (Submodule.mem_sup_left (Submodule.mem_sup_left hS_mid))
    have hu_in : u ∈ S_mid ⊔ A ⊔ B' := by
      simpa only [inv_smul_smul₀ hα] using (S_mid ⊔ A ⊔ B').smul_mem α⁻¹ hα_u
    exact hu hu_in

private lemma findGroupOuterLoop_spec {p n k d : ℕ} [Fact p.Prime] {X : Type*}
    {S A B' S' : Submodule (ZMod p) (Fin n → ZMod p)} {f : (Fin n → ZMod p) → X}
    {cache : (Fin n → ZMod p) → Option X} {fuel : ℕ}
    (hf : IsGSPFunction p n k S f) (hS' : S' ≤ S) (hAS : A ⊓ S = ⊥)
    (hB'_rank : Module.finrank (ZMod p) B' = d) (hAB' : A ⊓ B' = ⊥)
    (hAB'S : (A ⊔ B') ⊓ S = ⊥) (hdim : Module.finrank (ZMod p) A + (d + 1) ≤ n - k)
    (hk : k ≤ n) (hcache : CacheValid f cache ((A : Set _) ∪ (B' : Set _)))
    (hfuel : fuel = k - Module.finrank (ZMod p) S') :
    let res := (findGroupOuterLoop p n k X A B' S' cache fuel).eval f
    Module.finrank (ZMod p) res.1 = d + 1 ∧ A ⊓ res.1 = ⊥ ∧ (A ⊔ res.1) ⊓ S = ⊥ ∧
      S' ≤ res.2.1 ∧ res.2.1 ≤ S ∧ CacheValid f res.2.2 ((A : Set _) ∪ (res.1 : Set _)) ∧
      (A = ⊥ → (findGroupOuterLoop p n k X A B' S' cache fuel).cost f =
        (Module.finrank (ZMod p) res.2.1 - Module.finrank (ZMod p) S') +
          (p ^ (d + 1) - p ^ d)) ∧
      ((findGroupOuterLoop p n k X A B' S' cache fuel).cost f ≤
        (p ^ (d + 1) - p ^ d) +
          (Module.finrank (ZMod p) res.2.1 - Module.finrank (ZMod p) S') *
            (p ^ (d + 1) - p ^ d)) := by
  induction fuel using Nat.strong_induction_on generalizing S' cache with
  | _ fuel ih =>
    have hinner := findGroupInnerLoop_spec (X := X) hf hS' hB'_rank hdim hk hcache hfuel
    set inner := (findGroupInnerLoop p n X A B' S' cache fuel).eval f
    set u := inner.1
    set S_mid := inner.2.1
    set cache_u := inner.2.2
    obtain ⟨hS'_mid, hS_mid_S, hu_not, hno_inner, hcache_u, hcost_inner⟩ := hinner
    have hu_not_AB' : u ∉ A ⊔ B' := by
      intro h
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h
      change u ∉ S_mid ⊔ A ⊔ B' at hu_not
      rw [← hab] at hu_not
      exact hu_not (Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_sup_right ha))
        (Submodule.mem_sup_right hb))
    have hu_not_B' : u ∉ B' := fun h ↦ hu_not (Submodule.mem_sup_right h)
    set B_new : Submodule (ZMod p) (Fin n → ZMod p) := B' ⊔ (ZMod p ∙ u)
    have hBnew_rank : Module.finrank (ZMod p) B_new = d + 1 := by
      rw [Submodule.finrank_sup_span_singleton hu_not_B', hB'_rank]
    have hAB_new : A ⊓ B_new = ⊥ := by
      rw [inf_comm]
      have hB'A : B' ⊓ A = ⊥ := by rw [inf_comm]; exact hAB'
      refine (fact_join hB'A hu_not_B').mpr ?_
      rw [Set.eq_empty_iff_forall_notMem]
      intro x ⟨hxcos, hxA⟩
      rw [mem_coset_iff] at hxcos
      apply hu_not_AB'
      have hu_eq : u = x - (x - u) := by abel
      rw [hu_eq]
      exact Submodule.sub_mem _ (Submodule.mem_sup_left hxA) (Submodule.mem_sup_right hxcos)
    set cache_B := (queryFinsetTree (outerToQuery B' u).toList cache_u).eval f
    have hcache_B : CacheValid f cache_B ((A : Set _) ∪ (B_new : Set _)) := by
      have hvalid := cacheValid_queryFinsetTree hcache_u (outerToQuery B' u).toList
      refine hvalid.mono ?_
      intro y hy
      rcases hy with hyA | hyBnew
      · exact Or.inl (Set.mem_insert_of_mem u (Or.inl hyA))
      · by_cases hyu : y = u
        · rw [hyu]
          exact Or.inl (Set.mem_insert u _)
        · by_cases hyB' : y ∈ B'
          · exact Or.inl (Set.mem_insert_of_mem u (Or.inr hyB'))
          · refine Or.inr ?_
            rw [Set.mem_ofPred_eq, Finset.mem_toList, mem_outerToQuery_iff]
            exact ⟨hyBnew, hyu, hyB'⟩
    have hcost_Q :
        (queryFinsetTree (outerToQuery B' u).toList cache_u).cost f = p ^ (d + 1) - p ^ d - 1 := by
      rw [cost_queryFinsetTree, Finset.length_toList, card_outerToQuery hB'_rank hu_not_B']
    have hp_ge : 1 ≤ p ^ (d + 1) - p ^ d := by
      have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
      have h1 : 1 ≤ p ^ d := Nat.one_le_pow d p (by omega)
      have hpow : p ^ d * 2 ≤ p ^ d * p := Nat.mul_le_mul_left (p ^ d) hp2
      rw [← pow_succ] at hpow
      omega
    cases fuel with
    | zero =>
      have heval : (findGroupOuterLoop p n k X A B' S' cache 0).eval f =
          (B_new, S_mid, cache_B) := by
        rw [findGroupOuterLoop_def, eval_dtreeBind]
        dsimp only
        rw [eval_dtreeBind]
        rfl
      have hcost : (findGroupOuterLoop p n k X A B' S' cache 0).cost f =
          (findGroupInnerLoop p n X A B' S' cache 0).cost f +
            (queryFinsetTree (outerToQuery B' u).toList cache_u).cost f := by
        rw [findGroupOuterLoop_def, cost_dtreeBind]
        dsimp only
        rw [cost_dtreeBind, QueryComplexity.DTree.cost_leaf, add_zero]
      dsimp only
      rw [finrank_fst_congr heval, finrank_snd_fst_congr heval, heval, hcost]
      have hS'_eq : S' = S := by
        have hle : Module.finrank (ZMod p) S' ≤ k := by
          simpa only [hf.finrank_eq] using Submodule.finrank_mono hS'
        exact Submodule.eq_of_le_of_finrank_eq hS' (by rw [hf.finrank_eq]; omega)
      have hSmid_eq : S_mid = S := le_antisymm hS_mid_S (hS'_eq ▸ hS'_mid)
      have hAB_S : (A ⊔ B_new) ⊓ S = ⊥ := by
        refine outer_disjoint_of_no_col hAS fun a ha b hb hb0 hSmem ↦ ?_
        have heq : f a = f b := (hf.eq_iff a b).mpr hSmem
        have hnot := (outer_notMem_of_collision hf.2 hAB' hAB'S hu_not ha hb hb0 heq).2
        change a - b ∉ S_mid at hnot
        rw [hSmid_eq] at hnot
        exact hnot hSmem
      have hrank_eq : Module.finrank (ZMod p) S_mid - Module.finrank (ZMod p) S' = 0 := by
        have h1 : Module.finrank (ZMod p) S_mid = Module.finrank (ZMod p) S :=
          congrArg (fun M : Submodule (ZMod p) (Fin n → ZMod p) ↦ Module.finrank (ZMod p) M)
            hSmid_eq
        have h2 : Module.finrank (ZMod p) S' = Module.finrank (ZMod p) S :=
          congrArg (fun M : Submodule (ZMod p) (Fin n → ZMod p) ↦ Module.finrank (ZMod p) M)
            hS'_eq
        rw [h1, h2, Nat.sub_self]
      refine ⟨hBnew_rank, hAB_new, hAB_S, hS'_mid, hS_mid_S, hcache_B, ?_, ?_⟩
      · intro _
        rw [hcost_inner, hcost_Q, hrank_eq]
        omega
      · rw [hcost_inner, hcost_Q, hrank_eq]
        omega
    | succ fuel' =>
      rcases findOuterCollision_cases A B_new cache_B with
        ⟨hnone, hno_col⟩ | ⟨a, ha, b, hb, hb0, hcab, hsome⟩
      · have heval : (findGroupOuterLoop p n k X A B' S' cache (fuel' + 1)).eval f =
            (B_new, S_mid, cache_B) := by
          rw [findGroupOuterLoop_def, eval_dtreeBind]
          dsimp only
          rw [eval_dtreeBind, hnone]
          rfl
        have hcost : (findGroupOuterLoop p n k X A B' S' cache (fuel' + 1)).cost f =
            (findGroupInnerLoop p n X A B' S' cache (fuel' + 1)).cost f +
              (queryFinsetTree (outerToQuery B' u).toList cache_u).cost f := by
          rw [findGroupOuterLoop_def, cost_dtreeBind]
          dsimp only
          rw [cost_dtreeBind, hnone, QueryComplexity.DTree.cost_leaf, add_zero]
        dsimp only
        rw [finrank_fst_congr heval, finrank_snd_fst_congr heval, heval, hcost]
        have hAB_S : (A ⊔ B_new) ⊓ S = ⊥ := by
          refine outer_disjoint_of_no_col hAS fun a ha b hb hb0 hSmem ↦ ?_
          have hca : cache_B a = some (f a) := hcache_B.apply (Or.inl ha)
          have hcb : cache_B b = some (f b) := hcache_B.apply (Or.inr hb)
          have hne := hno_col a ha b hb hb0
          rw [hca, hcb, (hf.eq_iff a b).mpr hSmem] at hne
          exact hne rfl
        have hrank_le :
            Module.finrank (ZMod p) S_mid - Module.finrank (ZMod p) S' ≤
              (Module.finrank (ZMod p) S_mid - Module.finrank (ZMod p) S') *
                (p ^ (d + 1) - p ^ d) := by
          simpa only [mul_one] using
            Nat.mul_le_mul_left (Module.finrank (ZMod p) S_mid - Module.finrank (ZMod p) S') hp_ge
        refine ⟨hBnew_rank, hAB_new, hAB_S, hS'_mid, hS_mid_S, hcache_B, ?_, ?_⟩
        · intro _
          have hSm : inner.2.1 = S_mid := rfl
          rw [hcost_inner, hcost_Q, hSm]
          omega
        · have hSm : inner.2.1 = S_mid := rfl
          rw [hcost_inner, hcost_Q, hSm]
          omega
      · have hfab : f a = f b := by
          have hca : cache_B a = some (f a) := hcache_B.apply (Or.inl ha)
          have hcb : cache_B b = some (f b) := hcache_B.apply (Or.inr hb)
          rw [hca, hcb] at hcab
          exact Option.some.inj hcab
        obtain ⟨hab_S, hab_not⟩ := outer_notMem_of_collision hf.2 hAB' hAB'S hu_not ha hb hb0 hfab
        let S'' := S_mid ⊔ (ZMod p ∙ (a - b))
        have hS''_le : S'' ≤ S :=
          sup_le hS_mid_S (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hab_S))
        have hS''_rank : Module.finrank (ZMod p) S'' = Module.finrank (ZMod p) S_mid + 1 :=
          Submodule.finrank_sup_span_singleton hab_not
        have hS''_le_k : Module.finrank (ZMod p) S'' ≤ k := by
          simpa only [hf.finrank_eq] using Submodule.finrank_mono hS''_le
        have hS'_le_mid : Module.finrank (ZMod p) S' ≤ Module.finrank (ZMod p) S_mid :=
          Submodule.finrank_mono hS'_mid
        have hmin_eq : min (k - Module.finrank (ZMod p) S'') fuel' =
            k - Module.finrank (ZMod p) S'' := by
          apply min_eq_left
          omega
        have hlt_fuel : min (k - Module.finrank (ZMod p) S'') fuel' < fuel' + 1 :=
          Nat.lt_succ_of_le (Nat.min_le_right _ _)
        have hcache_rec : CacheValid f cache_B ((A : Set _) ∪ (B' : Set _)) :=
          hcache_B.mono fun x hx ↦ hx.imp_right fun hxB' ↦ Submodule.mem_sup_left hxB'
        have hrec := ih _ hlt_fuel hS''_le hcache_rec hmin_eq
        rcases hrec with ⟨h1, h2, h3, h4, h5, h6, _, h8⟩
        have heval : (findGroupOuterLoop p n k X A B' S' cache (fuel' + 1)).eval f =
            (findGroupOuterLoop p n k X A B' S'' cache_B
              (min (k - Module.finrank (ZMod p) S'') fuel')).eval f := by
          rw [findGroupOuterLoop_def, eval_dtreeBind]
          dsimp only
          rw [eval_dtreeBind, hsome]
        have hcost : (findGroupOuterLoop p n k X A B' S' cache (fuel' + 1)).cost f =
            (findGroupInnerLoop p n X A B' S' cache (fuel' + 1)).cost f +
              ((queryFinsetTree (outerToQuery B' u).toList cache_u).cost f +
                (findGroupOuterLoop p n k X A B' S'' cache_B
                  (min (k - Module.finrank (ZMod p) S'') fuel')).cost f) := by
          rw [findGroupOuterLoop_def, cost_dtreeBind]
          dsimp only
          rw [cost_dtreeBind, hsome]
        dsimp only
        rw [finrank_fst_congr heval, finrank_snd_fst_congr heval, heval, hcost]
        refine ⟨h1, h2, h3, le_trans hS'_mid (le_trans le_sup_left h4), h5, h6, ?_, ?_⟩
        · intro hAbot
          subst hAbot
          exfalso
          have hBS : B' ⊓ S = ⊥ := by simpa only [bot_sup_eq] using hAB'S
          have hBnewS : B_new ⊓ S = ⊥ := outer_bot_disjoint_of_inner hf.2 hBS hu_not_B' hno_inner
          have ha0 : a = 0 := (Submodule.mem_bot (ZMod p)).mp ha
          rw [ha0, zero_sub] at hab_S
          have hbS : b ∈ S := by
            have hneg := S.neg_mem hab_S
            rwa [neg_neg] at hneg
          have hb_mem : b ∈ B_new ⊓ S := ⟨hb, hbS⟩
          rw [hBnewS] at hb_mem
          exact hb0 ((Submodule.mem_bot (ZMod p)).mp hb_mem)
        · set M := p ^ (d + 1) - p ^ d
          set S₂ := (findGroupOuterLoop p n k X A B' S'' cache_B
            (min (k - Module.finrank (ZMod p) S'') fuel')).eval f |>.2.1
          have hS''_le_S₂ : Module.finrank (ZMod p) S'' ≤ Module.finrank (ZMod p) S₂ :=
            Submodule.finrank_mono h4
          have hrank_mid_diff :
              Module.finrank (ZMod p) S_mid - Module.finrank (ZMod p) S' ≤
                (Module.finrank (ZMod p) S_mid - Module.finrank (ZMod p) S') * M := by
            simpa only [mul_one] using
              Nat.mul_le_mul_left (Module.finrank (ZMod p) S_mid - Module.finrank (ZMod p) S') hp_ge
          have hsum_ranks :
              (Module.finrank (ZMod p) S_mid - Module.finrank (ZMod p) S') + 1 +
                (Module.finrank (ZMod p) S₂ - Module.finrank (ZMod p) S'') =
              Module.finrank (ZMod p) S₂ - Module.finrank (ZMod p) S' := by
            omega
          calc (findGroupInnerLoop p n X A B' S' cache (fuel' + 1)).cost f +
                  ((queryFinsetTree (outerToQuery B' u).toList cache_u).cost f +
                    (findGroupOuterLoop p n k X A B' S'' cache_B
                      (min (k - Module.finrank (ZMod p) S'') fuel')).cost f)
              ≤ (1 + (Module.finrank (ZMod p) S_mid - Module.finrank (ZMod p) S')) +
                  ((M - 1) +
                    (M + (Module.finrank (ZMod p) S₂ - Module.finrank (ZMod p) S'') * M)) := by
                rw [hcost_inner, hcost_Q]
                exact Nat.add_le_add_left (Nat.add_le_add_left h8 _) _
            _ = (Module.finrank (ZMod p) S_mid - Module.finrank (ZMod p) S') + M +
                  (M + (Module.finrank (ZMod p) S₂ - Module.finrank (ZMod p) S'') * M) := by
                omega
            _ ≤ (Module.finrank (ZMod p) S_mid - Module.finrank (ZMod p) S') * M + M +
                  (M + (Module.finrank (ZMod p) S₂ - Module.finrank (ZMod p) S'') * M) := by
                exact Nat.add_le_add_right (Nat.add_le_add_right hrank_mid_diff _) _
            _ = M + ((Module.finrank (ZMod p) S_mid - Module.finrank (ZMod p) S') + 1 +
                  (Module.finrank (ZMod p) S₂ - Module.finrank (ZMod p) S'')) * M := by
                ring
            _ = M + (Module.finrank (ZMod p) S₂ - Module.finrank (ZMod p) S') * M := by
                rw [hsum_ranks]

/-- Unified correctness and query-complexity specification of
`Papers.arxiv_1907_07367.findGroupTree`: given a valid $\mathsf{GSP}(p, n, k)$ oracle $f$ with
hidden subgroup $S$, $S_1 \le S$, $A \sqcap S = \bot$, $\dim A + d \le n - k$, $k \le n$, and
cached values on $A \cup \{0\}$, the tree outputs $(B, S_2, \mathrm{cache}_{\mathrm{out}})$ with
$\dim B = d$, $A \sqcap B = \bot$, $(A \sqcup B) \sqcap S = \bot$, $S_1 \le S_2 \le S$, valid
cache on $A \cup B$, exact cost $p^d - 1 + (k_2 - k_1)$ when $A = \bot$, cost $0$ when $d = 0$,
and cost at most $p^d - 1 + (k_2 - k_1)(p^d - p^{d - 1})$ when $1 \le d$. -/
theorem findGroupTree_spec {p n k d : ℕ} [Fact p.Prime] {X : Type*}
    {S A S₁ : Submodule (ZMod p) (Fin n → ZMod p)} {f : (Fin n → ZMod p) → X}
    {cache : (Fin n → ZMod p) → Option X}
    (hf : IsGSPFunction p n k S f) (hS₁ : S₁ ≤ S) (hAS : A ⊓ S = ⊥)
    (hdim : Module.finrank (ZMod p) A + d ≤ n - k) (hk : k ≤ n)
    (hcache : CacheValid f cache ((A : Set (Fin n → ZMod p)) ∪ {0})) :
    let res := (findGroupTree p n k X A S₁ cache d).eval f
    let k₁ := Module.finrank (ZMod p) S₁
    let k₂ := Module.finrank (ZMod p) res.2.1
    Module.finrank (ZMod p) res.1 = d ∧
      A ⊓ res.1 = ⊥ ∧
      (A ⊔ res.1) ⊓ S = ⊥ ∧
      (S₁ ≤ res.2.1 ∧ res.2.1 ≤ S) ∧
      CacheValid f res.2.2 ((A : Set (Fin n → ZMod p)) ∪ (res.1 : Set (Fin n → ZMod p))) ∧
      (A = ⊥ → (findGroupTree p n k X A S₁ cache d).cost f = p ^ d - 1 + (k₂ - k₁)) ∧
      (d = 0 → (findGroupTree p n k X A S₁ cache 0).cost f = 0) ∧
      (1 ≤ d → (findGroupTree p n k X A S₁ cache d).cost f ≤
        p ^ d - 1 + (k₂ - k₁) * (p ^ d - p ^ (d - 1))) := by
  induction d with
  | zero =>
    have heval : (findGroupTree p n k X A S₁ cache 0).eval f = (⊥, S₁, cache) := rfl
    have hcost : (findGroupTree p n k X A S₁ cache 0).cost f = 0 := rfl
    dsimp only
    rw [finrank_fst_congr heval, finrank_snd_fst_congr heval, heval, hcost]
    refine ⟨finrank_bot (ZMod p) _, inf_bot_eq A, ?_, ⟨le_rfl, hS₁⟩, ?_, ?_, fun _ ↦ rfl, ?_⟩
    · simpa only [sup_bot_eq] using hAS
    · refine hcache.mono ?_
      intro x hx
      rcases hx with hxA | hxbot
      · exact Or.inl hxA
      · exact Or.inr ((Submodule.mem_bot (ZMod p)).mp hxbot)
    · intro _
      simp
    · intro hd
      omega
  | succ d' ih =>
    have hdim' : Module.finrank (ZMod p) A + d' ≤ n - k := by omega
    obtain ⟨hB'_rank, hAB', hAB'S, ⟨hS₁', hS'_S⟩, hcache', hcost_bot', hcost_zero', hcost_ne'⟩ :=
      ih hdim'
    set prev := (findGroupTree p n k X A S₁ cache d').eval f
    set B' := prev.1
    set S' := prev.2.1
    set cache' := prev.2.2
    have houter := findGroupOuterLoop_spec (X := X) hf hS'_S hAS hB'_rank hAB' hAB'S hdim hk
      hcache' rfl
    rcases houter with ⟨hB_rank, hAB, hABS, hS'₂, hS₂S, hcache_out, houter_bot, houter_le⟩
    have heval : (findGroupTree p n k X A S₁ cache (d' + 1)).eval f =
        (findGroupOuterLoop p n k X A B' S' cache' (k - Module.finrank (ZMod p) S')).eval f := by
      rw [findGroupTree_succ, eval_dtreeBind]
    have hcost : (findGroupTree p n k X A S₁ cache (d' + 1)).cost f =
        (findGroupTree p n k X A S₁ cache d').cost f +
          (findGroupOuterLoop p n k X A B' S' cache' (k - Module.finrank (ZMod p) S')).cost f := by
      rw [findGroupTree_succ, cost_dtreeBind]
    dsimp only
    rw [finrank_fst_congr heval, finrank_snd_fst_congr heval, heval, hcost]
    have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
    have hpow_le : p ^ d' ≤ p ^ (d' + 1) := Nat.pow_le_pow_right hp1 (Nat.le_succ d')
    have hpow_pos : 1 ≤ p ^ d' := Nat.one_le_pow d' p hp1
    have hS₁_le_S' : Module.finrank (ZMod p) S₁ ≤ Module.finrank (ZMod p) S' :=
      Submodule.finrank_mono hS₁'
    set S₂ := (findGroupOuterLoop p n k X A B' S' cache'
      (k - Module.finrank (ZMod p) S')).eval f |>.2.1
    have hS'_le_S₂ : Module.finrank (ZMod p) S' ≤ Module.finrank (ZMod p) S₂ :=
      Submodule.finrank_mono hS'₂
    refine ⟨hB_rank, hAB, hABS, ⟨le_trans hS₁' hS'₂, hS₂S⟩, hcache_out, ?_, ?_, ?_⟩
    · intro hAbot
      rw [hcost_bot' hAbot, houter_bot hAbot]
      omega
    · intro h0
      exact absurd h0 (Nat.succ_ne_zero d')
    · intro _
      set M := p ^ (d' + 1) - p ^ d'
      have hprev_le :
          (findGroupTree p n k X A S₁ cache d').cost f ≤
            p ^ d' - 1 + (Module.finrank (ZMod p) S' - Module.finrank (ZMod p) S₁) * M := by
        rcases d' with _ | d''
        · rw [hcost_zero' rfl]
          exact Nat.zero_le _
        · have hM_mono : p ^ (d'' + 1) - p ^ d'' ≤ p ^ (d'' + 2) - p ^ (d'' + 1) := by
            have h1 : p ^ (d'' + 1) - p ^ d'' = p ^ d'' * (p - 1) := by
              rw [pow_succ, Nat.mul_sub_left_distrib, mul_one]
            have h2 : p ^ (d'' + 2) - p ^ (d'' + 1) = p ^ (d'' + 1) * (p - 1) := by
              rw [pow_succ, Nat.mul_sub_left_distrib, mul_one]
            rw [h1, h2]
            exact Nat.mul_le_mul_right (p - 1) (Nat.pow_le_pow_right hp1 (Nat.le_succ d''))
          exact (hcost_ne' (Nat.succ_pos d'')).trans
            (Nat.add_le_add_left (Nat.mul_le_mul_left _ hM_mono) _)
      have hsum_ranks :
          (Module.finrank (ZMod p) S' - Module.finrank (ZMod p) S₁) +
            (Module.finrank (ZMod p) S₂ - Module.finrank (ZMod p) S') =
            Module.finrank (ZMod p) S₂ - Module.finrank (ZMod p) S₁ := by
        omega
      calc (findGroupTree p n k X A S₁ cache d').cost f +
              (findGroupOuterLoop p n k X A B' S' cache' (k - Module.finrank (ZMod p) S')).cost f
          ≤ (p ^ d' - 1 + (Module.finrank (ZMod p) S' - Module.finrank (ZMod p) S₁) * M) +
              (M + (Module.finrank (ZMod p) S₂ - Module.finrank (ZMod p) S') * M) :=
            Nat.add_le_add hprev_le houter_le
        _ = (p ^ d' - 1 + M) +
              ((Module.finrank (ZMod p) S' - Module.finrank (ZMod p) S₁) +
                (Module.finrank (ZMod p) S₂ - Module.finrank (ZMod p) S')) * M := by
            ring
        _ = p ^ (d' + 1) - 1 + (Module.finrank (ZMod p) S₂ - Module.finrank (ZMod p) S₁) * M := by
            rw [hsum_ranks]
            omega

/-- Query-complexity bound for `Papers.arxiv_1907_07367.findGroupTree` in the case $A = \bot$:
the exact number of oracle queries issued is $p^d - 1 + (k_2 - k_1)$. -/
theorem lemma_querytime_bot {p n k d : ℕ} [Fact p.Prime] {X : Type*}
    {S A S₁ : Submodule (ZMod p) (Fin n → ZMod p)} {f : (Fin n → ZMod p) → X}
    {cache : (Fin n → ZMod p) → Option X}
    (hf : IsGSPFunction p n k S f) (hS₁ : S₁ ≤ S) (hA : A = ⊥)
    (hd : d ≤ n - k) (hk : k ≤ n) (hcache : CacheValid f cache ((A : Set _) ∪ {0})) :
    let res := (findGroupTree p n k X A S₁ cache d).eval f
    (findGroupTree p n k X A S₁ cache d).cost f =
      p ^ d - 1 + (Module.finrank (ZMod p) res.2.1 - Module.finrank (ZMod p) S₁) := by
  have hAS : A ⊓ S = ⊥ := by rw [hA, bot_inf_eq]
  have hdim : Module.finrank (ZMod p) A + d ≤ n - k := by
    rw [hA, finrank_bot, zero_add]
    exact hd
  exact (findGroupTree_spec hf hS₁ hAS hdim hk hcache).2.2.2.2.2.1 hA

/-- Query-complexity upper bound for `Papers.arxiv_1907_07367.findGroupTree` for $1 \le d$ (in
particular for $A \ne \bot$): the number of oracle queries issued is at most
$p^d - 1 + (k_2 - k_1)(p^d - p^{d - 1})$. -/
theorem lemma_querytime_ne_bot {p n k d : ℕ} [Fact p.Prime] {X : Type*}
    {S A S₁ : Submodule (ZMod p) (Fin n → ZMod p)} {f : (Fin n → ZMod p) → X}
    {cache : (Fin n → ZMod p) → Option X}
    (hf : IsGSPFunction p n k S f) (hS₁ : S₁ ≤ S) (hAS : A ⊓ S = ⊥)
    (hdim : Module.finrank (ZMod p) A + d ≤ n - k) (hk : k ≤ n)
    (hcache : CacheValid f cache ((A : Set _) ∪ {0})) (hd : 1 ≤ d) :
    let res := (findGroupTree p n k X A S₁ cache d).eval f
    (findGroupTree p n k X A S₁ cache d).cost f ≤
      p ^ d - 1 +
        (Module.finrank (ZMod p) res.2.1 - Module.finrank (ZMod p) S₁) *
          (p ^ d - p ^ (d - 1)) :=
  (findGroupTree_spec hf hS₁ hAS hdim hk hcache).2.2.2.2.2.2.2 hd

end VerificationAndComplexity

section ConcreteWitness

/-- Non-vacuity witness on the $4$-bit binary oracle `example1Func` ($p = 2, n = 4, k = 2$):
chaining two calls of `Papers.arxiv_1907_07367.findGroupTree` with $d = 1$ (first with
$A = \bot$, then with the resulting rank-$1$ subspace $A$) yields subspaces
$A, B \le \mathbb{F}_2^4$ of rank $1$ with $A \sqcap B = \bot$, $(A \sqcup B) \sqcap S = \bot$,
valid cache on $A \cup B$, and the exact and upper-bound query counts. -/
theorem findGroupTree_example1_witness :
    let cache₀ : (Fin 4 → ZMod 2) → Option (Fin 4 → ZMod 2) :=
      fun x ↦ if x = 0 then some (example1Func 0) else none
    let res₁ := (findGroupTree 2 4 2 (Fin 4 → ZMod 2) ⊥ ⊥ cache₀ 1).eval example1Func
    let res₂ := (findGroupTree 2 4 2 (Fin 4 → ZMod 2) res₁.1 res₁.2.1 res₁.2.2 1).eval
      example1Func
    Module.finrank (ZMod 2) res₁.1 = 1 ∧
      Module.finrank (ZMod 2) res₂.1 = 1 ∧
      res₁.1 ⊓ res₂.1 = ⊥ ∧
      (res₁.1 ⊔ res₂.1) ⊓ example1Subgroup = ⊥ ∧
      res₂.2.1 ≤ example1Subgroup ∧
      CacheValid example1Func res₂.2.2 ((res₁.1 : Set _) ∪ (res₂.1 : Set _)) ∧
      (findGroupTree 2 4 2 (Fin 4 → ZMod 2) ⊥ ⊥ cache₀ 1).cost example1Func =
        1 + Module.finrank (ZMod 2) res₁.2.1 ∧
      (findGroupTree 2 4 2 (Fin 4 → ZMod 2) res₁.1 res₁.2.1 res₁.2.2 1).cost example1Func ≤
        1 + (Module.finrank (ZMod 2) res₂.2.1 - Module.finrank (ZMod 2) res₁.2.1) := by
  intro cache₀ res₁ res₂
  have hcache₀ : CacheValid example1Func cache₀
      (((⊥ : Submodule (ZMod 2) (Fin 4 → ZMod 2)) : Set (Fin 4 → ZMod 2)) ∪ {0}) := by
    intro x hx
    have hx0 : x = 0 := by
      rcases hx with hxbot | hxzero
      · exact (Submodule.mem_bot (ZMod 2)).mp hxbot
      · exact Set.mem_singleton_iff.mp hxzero
    subst hx0
    simp [cache₀]
  have h1 := findGroupTree_spec (d := 1) (X := Fin 4 → ZMod 2) isGSPFunction_example1
    (bot_le : ⊥ ≤ example1Subgroup) (bot_inf_eq _) (by rw [finrank_bot]; omega) (by decide) hcache₀
  rcases h1 with ⟨hA_rank, -, hAS, ⟨-, hS₁_le⟩, hcache₁, hcost₁, -, -⟩
  have hAS' : res₁.1 ⊓ example1Subgroup = ⊥ := by
    simpa only [bot_sup_eq] using hAS
  have hcache₁' : CacheValid example1Func res₁.2.2 ((res₁.1 : Set (Fin 4 → ZMod 2)) ∪ {0}) := by
    refine hcache₁.mono ?_
    intro x hx
    rcases hx with hxA | hx0
    · exact Or.inr hxA
    · have hx0' : x = 0 := Set.mem_singleton_iff.mp hx0
      exact Or.inr (hx0' ▸ Submodule.zero_mem _)
  have h2 := findGroupTree_spec (d := 1) (X := Fin 4 → ZMod 2) isGSPFunction_example1
    hS₁_le hAS' (by rw [hA_rank]) (by decide) hcache₁'
  rcases h2 with ⟨hB_rank, hAB, hABS, ⟨-, hS₂_le⟩, hcache₂, -, -, hcost₂⟩
  refine ⟨hA_rank, hB_rank, hAB, hABS, hS₂_le, hcache₂, ?_, ?_⟩
  · dsimp only [res₁]
    simpa only [finrank_bot, Nat.sub_zero, Nat.reducePow, Nat.add_one_sub_one] using hcost₁ rfl
  · dsimp only [res₁, res₂]
    simpa only [Nat.reducePow, Nat.add_one_sub_one, Nat.sub_self, pow_zero, Nat.sub_one_mul,
      mul_one] using hcost₂ le_rfl

end ConcreteWitness

end Papers.arxiv_1907_07367

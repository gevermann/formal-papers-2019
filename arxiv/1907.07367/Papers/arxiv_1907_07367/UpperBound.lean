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

public import PaperLib.LinearAlgebra.Basis.SubspaceComplement
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_1907_07367.FindGroup

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Upper Bound and Algorithm for Generalized Simon's Problem

This module formalizes the deterministic decision tree algorithm solving generalized Simon's
problem $\mathsf{GSP}(p, n, k)$, its correctness and query-complexity analysis, the asymptotic
upper bound $O(\max\{k, \sqrt{k \cdot p^{n - k}}\})$ (`Papers.arxiv_1907_07367.th_upper`),
and a concrete joint non-vacuity check on `example1Func` (`arXiv:1907.07367v6`) under standard
Lean axioms.

## Main definitions

- `Papers.arxiv_1907_07367.queryCosetCollisions`: sequential decision-tree combinator querying
  cosets $A + w$ and collecting difference vectors $a - b \in (B \sqcup A + w) \cap S$ from
  collisions with $b \in B$.
- `Papers.arxiv_1907_07367.findSTree`: deterministic decision tree directly implementing
  Algorithm  (`GSP_new.tex:727-746`), calling `findGroupTree` with rank
  $n - k - d$ in Step 2 and rank $d$ in Step 3, then querying cosets of the rank-$d$ subgroup
  to lift a complementary basis into $S$.

## Main results

- `Papers.arxiv_1907_07367.findSTree_spec`: exact correctness and worst-case query bound
  $p^{n - k - d} + (k + 1) p^d$ for `findSTree` for every $0 \le d \le n - k$.
- `Papers.arxiv_1907_07367.th_upper`: main upper-bound theorem showing
  that for prime $p$ and $1 \le k < n$, taking $d = 0$ when $p^{n - k} \le k$ and the integer
  floor $d = \lfloor (n - k - \lfloor \log_p k \rfloor) / 2 \rfloor$ otherwise yields a
  deterministic solver making at most $3 \sqrt{p} \max\{k, \sqrt{k \cdot p^{n - k}}\}$ queries
  (where $3\sqrt{p} = O(1)$ for fixed prime $p$).
- `Papers.arxiv_1907_07367.findSTree_example1_witness`: joint non-vacuity check of `findSTree`
  and `th_upper` on the $4$-bit binary oracle `example1Func`.

## Source correspondence

- `GSP_new.tex` (`arXiv:1907.07367v6`):
  - Algorithm  (`GSP_new.tex:727-746`) and complexity analysis
    (`GSP_new.tex:796-821`): `Papers.arxiv_1907_07367.findSTree`,
    `Papers.arxiv_1907_07367.findSTree_spec`.
  - Theorem  (`GSP_new.tex:223-226`, `GSP_new.tex:649-651`, proof at
    `GSP_new.tex:796-821`): `Papers.arxiv_1907_07367.th_upper`. Note that the real-valued
    choice $d = (n - k - \log_p k) / 2$ in `GSP_new.tex:803` is rounded to the integer floor
    $d = \lfloor (n - k - \lfloor \log_p k \rfloor) / 2 \rfloor \in \mathbb{N}$, yielding the
    explicit constant $3 \sqrt{p}$ (which is $O(1)$ for fixed prime $p$).
-/

public section

namespace Papers.arxiv_1907_07367

open PaperLib.QueryComplexity

section CosetCollisionSearch

/-- Sequentially queries every element of the cosets $A + w$ for $w \in ws$, updating the partial
cache and recording a collision difference $a - b$ ($a \in A + w$, $b \in B$, matching cached
oracle answers) for each $w \in ws$. -/
noncomputable def queryCosetCollisions (p n : ℕ) [Fact p.Prime] (X : Type*)
    (A B : Submodule (ZMod p) (Fin n → ZMod p))
    (ws : List (Fin n → ZMod p)) (cache : (Fin n → ZMod p) → Option X) :
    QueryComplexity.DTree (Fin n → ZMod p) X
      (List (Fin n → ZMod p) × ((Fin n → ZMod p) → Option X)) :=
  match ws with
  | [] => .leaf ([], cache)
  | w :: rest =>
    dtreeBind (queryFinsetTree (cosetFinset A w).toList cache) fun cache' ↦
      let s : Fin n → ZMod p := by
        classical
        exact if h : ∃ a ∈ cosetFinset A w, ∃ b ∈ B, cache' a = cache' b
          then Classical.choose h - Classical.choose (Classical.choose_spec h).2
          else 0
      dtreeBind (queryCosetCollisions p n X A B rest cache') fun (ss, cache'') ↦
        .leaf (s :: ss, cache'')

/-- Definitional unfolding of `Papers.arxiv_1907_07367.queryCosetCollisions`. -/
lemma queryCosetCollisions_def (p n : ℕ) [Fact p.Prime] (X : Type*)
    (A B : Submodule (ZMod p) (Fin n → ZMod p))
    (ws : List (Fin n → ZMod p)) (cache : (Fin n → ZMod p) → Option X) :
    queryCosetCollisions p n X A B ws cache =
      match ws with
      | [] => .leaf ([], cache)
      | w :: rest =>
        dtreeBind (queryFinsetTree (cosetFinset A w).toList cache) fun cache' ↦
          let s : Fin n → ZMod p := by
            classical
            exact if h : ∃ a ∈ cosetFinset A w, ∃ b ∈ B, cache' a = cache' b
              then Classical.choose h - Classical.choose (Classical.choose_spec h).2
              else 0
          dtreeBind (queryCosetCollisions p n X A B rest cache') fun (ss, cache'') ↦
            .leaf (s :: ss, cache'') := by
  cases ws <;> rfl

/-- Base case `ws = []` for `Papers.arxiv_1907_07367.queryCosetCollisions`. -/
@[simp, grind =]
lemma queryCosetCollisions_nil (p n : ℕ) [Fact p.Prime] (X : Type*)
    (A B : Submodule (ZMod p) (Fin n → ZMod p)) (cache : (Fin n → ZMod p) → Option X) :
    queryCosetCollisions p n X A B [] cache = .leaf ([], cache) := by
  rfl

/-- Inductive step `w :: rest` for `Papers.arxiv_1907_07367.queryCosetCollisions`. -/
@[simp, grind =]
lemma queryCosetCollisions_cons (p n : ℕ) [Fact p.Prime] (X : Type*)
    (A B : Submodule (ZMod p) (Fin n → ZMod p))
    (w : Fin n → ZMod p) (rest : List (Fin n → ZMod p))
    (cache : (Fin n → ZMod p) → Option X) :
    queryCosetCollisions p n X A B (w :: rest) cache =
      dtreeBind (queryFinsetTree (cosetFinset A w).toList cache) fun cache' ↦
        let s : Fin n → ZMod p := by
          classical
          exact if h : ∃ a ∈ cosetFinset A w, ∃ b ∈ B, cache' a = cache' b
            then Classical.choose h - Classical.choose (Classical.choose_spec h).2
            else 0
        dtreeBind (queryCosetCollisions p n X A B rest cache') fun (ss, cache'') ↦
          .leaf (s :: ss, cache'') := by
  rfl

private lemma coset_sup_split_exists {p n k : ℕ} [Fact p.Prime] {X : Type*}
    {A B S : Submodule (ZMod p) (Fin n → ZMod p)} {f : (Fin n → ZMod p) → X}
    (hf : IsGSPFunction p n k S f)
    (hVS : (B ⊔ A) ⊓ S = ⊥) (hV : Module.finrank (ZMod p) ↥(B ⊔ A) = n - k)
    (hk : k ≤ n) {w : Fin n → ZMod p} (hw : w ∉ B ⊔ A) :
    ∃ a ∈ cosetFinset A w, ∃ b ∈ B, f a = f b := by
  obtain ⟨s, hs_cos, hs_S⟩ := lemma_coset hVS hV hf.finrank_eq hk hw
  rw [mem_coset_iff] at hs_cos
  obtain ⟨b₀, hb₀, a₀, ha₀, hab⟩ := Submodule.mem_sup.mp hs_cos
  refine ⟨a₀ + w, ?_, -b₀, B.neg_mem hb₀, ?_⟩
  · rw [mem_cosetFinset_iff, add_sub_cancel_right]
    exact ha₀
  · rw [hf.eq_iff]
    have heq : a₀ + w - -b₀ = (b₀ + a₀) + w := by abel
    rw [heq, hab, sub_add_cancel]
    exact hs_S

private lemma queryCosetCollisions_spec {p n k : ℕ} [Fact p.Prime] {X : Type*}
    {A B S : Submodule (ZMod p) (Fin n → ZMod p)} {f : (Fin n → ZMod p) → X}
    (hf : IsGSPFunction p n k S f)
    (hVS : (B ⊔ A) ⊓ S = ⊥) (hV : Module.finrank (ZMod p) ↥(B ⊔ A) = n - k)
    (hk : k ≤ n) (ws : List (Fin n → ZMod p)) (hws : ∀ w ∈ ws, w ∉ B ⊔ A)
    {cache : (Fin n → ZMod p) → Option X} (hcache : CacheValid f cache (B : Set (Fin n → ZMod p))) :
    let res := (queryCosetCollisions p n X A B ws cache).eval f
    List.Forall₂ (fun s w ↦ s ∈ coset (B ⊔ A) w ∧ s ∈ S) res.1 ws ∧
      CacheValid f res.2 (B : Set (Fin n → ZMod p)) ∧
      (queryCosetCollisions p n X A B ws cache).cost f =
        ws.length * p ^ Module.finrank (ZMod p) A := by
  induction ws generalizing cache with
  | nil =>
    dsimp only
    rw [queryCosetCollisions_nil, QueryComplexity.DTree.eval_leaf,
      QueryComplexity.DTree.cost_leaf, List.length_nil, zero_mul]
    exact ⟨List.Forall₂.nil, hcache, rfl⟩
  | cons w rest ih =>
    have hw_not : w ∉ B ⊔ A := hws w List.mem_cons_self
    have hrest_not : ∀ w' ∈ rest, w' ∉ B ⊔ A := fun w' hw' ↦ hws w' (List.mem_cons_of_mem w hw')
    set cache' := (queryFinsetTree (cosetFinset A w).toList cache).eval f
    have hcache' : CacheValid f cache' ((B : Set _) ∪ (cosetFinset A w : Set _)) := by
      have hv := cacheValid_queryFinsetTree hcache (cosetFinset A w).toList
      refine hv.mono ?_
      intro x hx
      rcases hx with hxB | hxC
      · exact Or.inl hxB
      · refine Or.inr ?_
        rw [Set.mem_ofPred_eq, Finset.mem_toList]
        exact hxC
    have hcache'_B : CacheValid f cache' (B : Set _) := hcache'.mono Set.subset_union_left
    obtain ⟨a₀, ha₀, b₀, hb₀, hfab₀⟩ := coset_sup_split_exists hf hVS hV hk hw_not
    have hex_cache : ∃ a ∈ cosetFinset A w, ∃ b ∈ B, cache' a = cache' b := by
      refine ⟨a₀, ha₀, b₀, hb₀, ?_⟩
      rw [hcache'.apply (Or.inr ha₀), hcache'.apply (Or.inl hb₀), hfab₀]
    classical
    let s : Fin n → ZMod p :=
      if h : ∃ a ∈ cosetFinset A w, ∃ b ∈ B, cache' a = cache' b
        then Classical.choose h - Classical.choose (Classical.choose_spec h).2
        else 0
    have hs_prop : s ∈ coset (B ⊔ A) w ∧ s ∈ S := by
      have ha_spec := Classical.choose_spec hex_cache
      have hb_spec := Classical.choose_spec ha_spec.2
      set a := Classical.choose hex_cache
      set b := Classical.choose ha_spec.2
      have ha_cos : a ∈ cosetFinset A w := ha_spec.1
      have hb_B : b ∈ B := hb_spec.1
      have hcab : cache' a = cache' b := hb_spec.2
      have hfab : f a = f b := by
        rw [hcache'.apply (Or.inr ha_cos), hcache'.apply (Or.inl hb_B)] at hcab
        exact Option.some.inj hcab
      have hs_val : s = a - b := by
        simp only [s, hex_cache, ↓reduceDIte]
        rfl
      rw [hs_val]
      refine ⟨?_, (hf.eq_iff a b).mp hfab⟩
      rw [mem_coset_iff]
      have haw : a - w ∈ A := mem_cosetFinset_iff.mp ha_cos
      have hsub : a - b - w = (a - w) - b := by abel
      rw [hsub]
      exact Submodule.sub_mem _ (Submodule.mem_sup_right haw) (Submodule.mem_sup_left hb_B)
    have hrec := ih hrest_not hcache'_B
    rcases hrec with ⟨hlist_rec, hcache_rec, hcost_rec⟩
    have heval : (queryCosetCollisions p n X A B (w :: rest) cache).eval f =
        (s :: ((queryCosetCollisions p n X A B rest cache').eval f).1,
          ((queryCosetCollisions p n X A B rest cache').eval f).2) := by
      rw [queryCosetCollisions_cons, eval_dtreeBind]
      dsimp only
      rw [eval_dtreeBind]
      rfl
    have hcost_head : (queryFinsetTree (cosetFinset A w).toList cache).cost f =
        p ^ Module.finrank (ZMod p) A := by
      rw [cost_queryFinsetTree, Finset.length_toList, card_cosetFinset]
    have hcost : (queryCosetCollisions p n X A B (w :: rest) cache).cost f =
        p ^ Module.finrank (ZMod p) A +
          (queryCosetCollisions p n X A B rest cache').cost f := by
      rw [queryCosetCollisions_cons, cost_dtreeBind]
      dsimp only
      rw [cost_dtreeBind, QueryComplexity.DTree.cost_leaf, add_zero, hcost_head]
    dsimp only
    rw [heval, hcost, hcost_rec]
    refine ⟨List.Forall₂.cons hs_prop hlist_rec, hcache_rec, ?_⟩
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm]

private lemma span_of_forall₂_coset {p n k : ℕ} [Fact p.Prime]
    {V S S₂ W : Submodule (ZMod p) (Fin n → ZMod p)}
    (hVS : V ⊓ S = ⊥) (hV : Module.finrank (ZMod p) V = n - k)
    (hS : Module.finrank (ZMod p) S = k) (hk : k ≤ n)
    (hS₂ : S₂ ≤ S) (hW : IsCompl (V ⊔ S₂) W)
    (bW : Module.Basis (Fin (Module.finrank (ZMod p) W)) (ZMod p) W)
    {ss : List (Fin n → ZMod p)}
    (hlist : List.Forall₂ (fun s w ↦ s ∈ coset V w ∧ s ∈ S) ss
      (List.ofFn fun i : Fin (Module.finrank (ZMod p) W) ↦ (bW i : Fin n → ZMod p))) :
    S₂ ⊔ Submodule.span (ZMod p) {x | x ∈ ss} = S := by
  have hlen : ss.length = Module.finrank (ZMod p) W := by
    rw [hlist.length_eq, List.length_ofFn]
  let s : Fin (Module.finrank (ZMod p) W) → (Fin n → ZMod p) := fun i ↦
    ss[i]'(by rw [hlen]; exact i.isLt)
  have hs : ∀ i, s i ∈ coset V (bW i : Fin n → ZMod p) ∧ s i ∈ S := by
    intro i
    have hget := List.forall₂_iff_get.mp hlist
    have hi_ss : i.1 < ss.length := by rw [hlen]; exact i.isLt
    have hi_ofFn : i.1 < (List.ofFn fun i : Fin (Module.finrank (ZMod p) W) ↦
        (bW i : Fin n → ZMod p)).length := by
      rw [List.length_ofFn]
      exact i.isLt
    have hrel := hget.2 i.1 hi_ss hi_ofFn
    simpa [s] using hrel
  have hrange : Set.range s = {x | x ∈ ss} := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact List.getElem_mem _
    · intro hx
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
      have hjW : j < Module.finrank (ZMod p) W := by rwa [← hlen]
      exact ⟨⟨j, hjW⟩, rfl⟩
  rw [← hrange]
  exact lemma_findS hVS hV hS hk hS₂ hW bW s hs

end CosetCollisionSearch

section MainAlgorithm

/-- Deterministic decision tree directly implementing Algorithm
(`GSP_new.tex:727-746`) to solve $\mathsf{GSP}(p, n, k)$: queries $0$, calls `findGroupTree`
with rank $n - k - d$ from $(\bot, \bot)$ to obtain a rank-$(n - k - d)$ subgroup and $S_1$,
calls `findGroupTree` with rank $d$ from that pair to obtain a complementary rank-$d$ subgroup
and $S_2$, complements their join with $S_2$ by $W$, and queries cosets of the rank-$d$
subgroup to lift a basis of $W$ into $S$. -/
noncomputable def findSTree (p n k d : ℕ) [Fact p.Prime] (X : Type*) :
    QueryComplexity.DTree (Fin n → ZMod p) X (Submodule (ZMod p) (Fin n → ZMod p)) :=
  .node (0 : Fin n → ZMod p) fun v₀ ↦
    let cache₀ : (Fin n → ZMod p) → Option X := fun x ↦ if x = 0 then some v₀ else none
    dtreeBind (findGroupTree p n k X ⊥ ⊥ cache₀ (n - k - d)) fun (B, S₁, cache₁) ↦
      dtreeBind (findGroupTree p n k X B S₁ cache₁ d) fun (A, S₂, cache₂) ↦
        let V := B ⊔ A
        let W := (V ⊔ S₂).complement
        let bW := Module.finBasis (ZMod p) W
        let ws := List.ofFn fun i : Fin (Module.finrank (ZMod p) W) ↦ (bW i : Fin n → ZMod p)
        dtreeBind (queryCosetCollisions p n X A B ws cache₂) fun (ss, _) ↦
          .leaf (S₂ ⊔ Submodule.span (ZMod p) {x | x ∈ ss})

/-- Definitional equality for `Papers.arxiv_1907_07367.findSTree`. -/
lemma findSTree_def (p n k d : ℕ) [Fact p.Prime] (X : Type*) :
    findSTree p n k d X =
      .node (0 : Fin n → ZMod p) fun v₀ ↦
        let cache₀ : (Fin n → ZMod p) → Option X := fun x ↦ if x = 0 then some v₀ else none
        dtreeBind (findGroupTree p n k X ⊥ ⊥ cache₀ (n - k - d)) fun (B, S₁, cache₁) ↦
          dtreeBind (findGroupTree p n k X B S₁ cache₁ d) fun (A, S₂, cache₂) ↦
            let V := B ⊔ A
            let W := (V ⊔ S₂).complement
            let bW := Module.finBasis (ZMod p) W
            let ws := List.ofFn fun i : Fin (Module.finrank (ZMod p) W) ↦ (bW i : Fin n → ZMod p)
            dtreeBind (queryCosetCollisions p n X A B ws cache₂) fun (ss, _) ↦
              .leaf (S₂ ⊔ Submodule.span (ZMod p) {x | x ∈ ss}) := by
  rfl

private lemma finrank_complement_of_disjoint {p n k : ℕ} [Fact p.Prime]
    {V S S₂ : Submodule (ZMod p) (Fin n → ZMod p)}
    (hVS : V ⊓ S = ⊥) (hV : Module.finrank (ZMod p) V = n - k)
    (hS : Module.finrank (ZMod p) S = k) (hk : k ≤ n) (hS₂ : S₂ ≤ S) :
    Module.finrank (ZMod p) (V ⊔ S₂).complement = k - Module.finrank (ZMod p) S₂ := by
  have hVS₂_inf : V ⊓ S₂ = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxV, hxS₂⟩
    have hx : x ∈ V ⊓ S := ⟨hxV, hS₂ hxS₂⟩
    rwa [hVS] at hx
  have hVS₂_rank : Module.finrank (ZMod p) ↥(V ⊔ S₂) = (n - k) + Module.finrank (ZMod p) S₂ := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq V S₂
    rwa [hVS₂_inf, finrank_bot, add_zero, hV] at hsum
  have hcomp := Submodule.finrank_add_finrank_complement (V ⊔ S₂)
  rw [Module.finrank_fin_fun, hVS₂_rank] at hcomp
  have hS₂_le : Module.finrank (ZMod p) S₂ ≤ k := by
    simpa only [hS] using Submodule.finrank_mono hS₂
  omega

private lemma basis_notMem_left_of_isCompl {p n : ℕ} [Fact p.Prime] {ι : Type*}
    {V S₂ W : Submodule (ZMod p) (Fin n → ZMod p)}
    (hW : IsCompl (V ⊔ S₂) W) (bW : Module.Basis ι (ZMod p) W) (i : ι) :
    (bW i : Fin n → ZMod p) ∉ V := by
  intro hv
  have hmem : (bW i : Fin n → ZMod p) ∈ (V ⊔ S₂) ⊓ W :=
    ⟨Submodule.mem_sup_left hv, (bW i).2⟩
  rw [hW.inf_eq_bot] at hmem
  have hzero : bW i = 0 := Subtype.ext ((Submodule.mem_bot (ZMod p)).mp hmem)
  exact bW.ne_zero i hzero

/-- Exact correctness and worst-case query bound for `Papers.arxiv_1907_07367.findSTree`
(Algorithm , `GSP_new.tex:727-746`, complexity analysis `GSP_new.tex:796-802`):
for every $k \le n$, $d \le n - k$, and $\mathsf{GSP}(p, n, k)$ oracle $f$ with hidden subgroup
$S$, `findSTree p n k d X` outputs $S$ using at most $p^{n - k - d} + (k + 1) p^d$ queries. -/
theorem findSTree_spec {p n k d : ℕ} [Fact p.Prime] (X : Type*)
    (hk : k ≤ n) (hd : d ≤ n - k)
    {S : Submodule (ZMod p) (Fin n → ZMod p)} {f : (Fin n → ZMod p) → X}
    (hf : IsGSPFunction p n k S f) :
    (findSTree p n k d X).eval f = S ∧
      (findSTree p n k d X).cost f ≤ p ^ (n - k - d) + (k + 1) * p ^ d := by
  let cache₀ : (Fin n → ZMod p) → Option X := fun x ↦ if x = 0 then some (f 0) else none
  have hcache₀ : CacheValid f cache₀
      (((⊥ : Submodule (ZMod p) (Fin n → ZMod p)) : Set (Fin n → ZMod p)) ∪ {0}) := by
    intro x hx
    have hx0 : x = 0 := by
      rcases hx with hxbot | hxzero
      · exact (Submodule.mem_bot (ZMod p)).mp hxbot
      · exact Set.mem_singleton_iff.mp hxzero
    subst hx0
    simp [cache₀]
  have hdim1 : Module.finrank (ZMod p) (⊥ : Submodule (ZMod p) (Fin n → ZMod p)) +
      (n - k - d) ≤ n - k := by
    rw [finrank_bot, zero_add]
    exact Nat.sub_le _ _
  have h1 := findGroupTree_spec (d := n - k - d) (X := X) hf (bot_le : ⊥ ≤ S)
    (bot_inf_eq S) hdim1 hk hcache₀
  set res₁ := (findGroupTree p n k X ⊥ ⊥ cache₀ (n - k - d)).eval f
  set B := res₁.1
  set S₁ := res₁.2.1
  set cache₁ := res₁.2.2
  rcases h1 with ⟨hB_rank, -, hBS_sup, ⟨-, hS₁_S⟩, hcache₁, hcost₁_bot, -, -⟩
  have hBS : B ⊓ S = ⊥ := by simpa only [bot_sup_eq] using hBS_sup
  have hcache₁' : CacheValid f cache₁ ((B : Set (Fin n → ZMod p)) ∪ {0}) := by
    refine hcache₁.mono ?_
    intro x hx
    rcases hx with hxB | hx0
    · exact Or.inr hxB
    · have hx0' : x = 0 := Set.mem_singleton_iff.mp hx0
      exact Or.inr (hx0' ▸ B.zero_mem)
  have hdim2 : Module.finrank (ZMod p) B + d ≤ n - k := by
    rw [hB_rank, Nat.sub_add_cancel hd]
  have h2 := findGroupTree_spec (d := d) (X := X) hf hS₁_S hBS hdim2 hk hcache₁'
  set res₂ := (findGroupTree p n k X B S₁ cache₁ d).eval f
  set A := res₂.1
  set S₂ := res₂.2.1
  set cache₂ := res₂.2.2
  rcases h2 with ⟨hA_rank, hBA, hBAS, ⟨hS₁₂, hS₂_S⟩, hcache₂, -, hcost₂_zero, hcost₂_ne⟩
  set V := B ⊔ A
  set W := (V ⊔ S₂).complement
  set bW := Module.finBasis (ZMod p) W
  set ws := List.ofFn fun i : Fin (Module.finrank (ZMod p) W) ↦ (bW i : Fin n → ZMod p)
  have hW_compl : IsCompl (V ⊔ S₂) W := Submodule.isCompl_complement (V ⊔ S₂)
  have hV_rank : Module.finrank (ZMod p) V = n - k := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq B A
    rw [hBA, finrank_bot, add_zero, hB_rank, hA_rank, Nat.sub_add_cancel hd] at hsum
    exact hsum
  have hws_not : ∀ w ∈ ws, w ∉ V := by
    intro w hw
    rw [List.mem_ofFn] at hw
    obtain ⟨i, rfl⟩ := hw
    exact basis_notMem_left_of_isCompl hW_compl bW i
  have hcache₂_B : CacheValid f cache₂ (B : Set _) := hcache₂.mono Set.subset_union_left
  have h3 := queryCosetCollisions_spec (X := X) hf hBAS hV_rank hk ws hws_not hcache₂_B
  rcases h3 with ⟨hlist, -, hcost₃⟩
  have heval_eq : (findSTree p n k d X).eval f =
      S₂ ⊔ Submodule.span (ZMod p)
        {x | x ∈ ((queryCosetCollisions p n X A B ws cache₂).eval f).1} := by
    rw [findSTree_def, QueryComplexity.DTree.eval_node]
    dsimp only
    rw [eval_dtreeBind, eval_dtreeBind, eval_dtreeBind]
    rfl
  have hcost_eq : (findSTree p n k d X).cost f =
      1 + ((findGroupTree p n k X ⊥ ⊥ cache₀ (n - k - d)).cost f +
        ((findGroupTree p n k X B S₁ cache₁ d).cost f +
          (queryCosetCollisions p n X A B ws cache₂).cost f)) := by
    rw [findSTree_def, QueryComplexity.DTree.cost_node]
    dsimp only
    rw [cost_dtreeBind, cost_dtreeBind, cost_dtreeBind,
      QueryComplexity.DTree.cost_leaf, add_zero]
  refine ⟨?_, ?_⟩
  · rw [heval_eq]
    exact span_of_forall₂_coset hBAS hV_rank hf.finrank_eq hk hS₂_S hW_compl bW hlist
  · have hW_rank : Module.finrank (ZMod p) W = k - Module.finrank (ZMod p) S₂ :=
      finrank_complement_of_disjoint hBAS hV_rank hf.finrank_eq hk hS₂_S
    have hcost₁_eq : (findGroupTree p n k X ⊥ ⊥ cache₀ (n - k - d)).cost f =
        p ^ (n - k - d) - 1 + Module.finrank (ZMod p) S₁ := by
      simpa only [finrank_bot, Nat.sub_zero] using hcost₁_bot rfl
    have hcost₃_eq : (queryCosetCollisions p n X A B ws cache₂).cost f =
        (k - Module.finrank (ZMod p) S₂) * p ^ d := by
      rw [hcost₃, List.length_ofFn, hW_rank, hA_rank]
    have hp_pos : 1 ≤ p := (Fact.out : p.Prime).one_le
    have hpow1_pos : 1 ≤ p ^ (n - k - d) := Nat.one_le_pow _ p hp_pos
    have hpow2_pos : 1 ≤ p ^ d := Nat.one_le_pow d p hp_pos
    have hk₁_le_k₂ : Module.finrank (ZMod p) S₁ ≤ Module.finrank (ZMod p) S₂ :=
      Submodule.finrank_mono hS₁₂
    have hk₂_le_k : Module.finrank (ZMod p) S₂ ≤ k := by
      simpa only [hf.finrank_eq] using Submodule.finrank_mono hS₂_S
    have hk₁_le_k : Module.finrank (ZMod p) S₁ ≤ k := hk₁_le_k₂.trans hk₂_le_k
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · have hS₂_eq : S₂ = S₁ := by
        dsimp only [S₂, res₂]
        rw [findGroupTree_zero, QueryComplexity.DTree.eval_leaf]
      have hcost₂_eq : (findGroupTree p n k X B S₁ cache₁ 0).cost f = 0 := hcost₂_zero rfl
      rw [hcost_eq, hcost₁_eq, hcost₂_eq, hcost₃_eq, hS₂_eq]
      simp only [Nat.sub_zero, pow_zero, mul_one]
      omega
    · have hcost₂_le : (findGroupTree p n k X B S₁ cache₁ d).cost f ≤
          p ^ d - 1 + (Module.finrank (ZMod p) S₂ - Module.finrank (ZMod p) S₁) *
            (p ^ d - p ^ (d - 1)) := hcost₂_ne hd_pos
      have hcost₂_le' : (findGroupTree p n k X B S₁ cache₁ d).cost f ≤
          p ^ d - 1 + (Module.finrank (ZMod p) S₂ - Module.finrank (ZMod p) S₁) * p ^ d :=
        hcost₂_le.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _)
      have hk₁_mul : Module.finrank (ZMod p) S₁ ≤ Module.finrank (ZMod p) S₁ * p ^ d := by
        simpa only [mul_one] using Nat.mul_le_mul_left (Module.finrank (ZMod p) S₁) hpow2_pos
      have hsum_mid : (Module.finrank (ZMod p) S₂ - Module.finrank (ZMod p) S₁) +
          (k - Module.finrank (ZMod p) S₂) = k - Module.finrank (ZMod p) S₁ :=
        (Nat.add_comm _ _).trans (Nat.sub_add_sub_cancel hk₂_le_k hk₁_le_k₂)
      have hk_mul : Module.finrank (ZMod p) S₁ * p ^ d + (k - Module.finrank (ZMod p) S₁) * p ^ d =
          k * p ^ d := by
        rw [← Nat.add_mul, Nat.add_sub_of_le hk₁_le_k]
      rw [hcost_eq, hcost₁_eq, hcost₃_eq]
      calc 1 + (p ^ (n - k - d) - 1 + Module.finrank (ZMod p) S₁ +
            ((findGroupTree p n k X B S₁ cache₁ d).cost f +
              (k - Module.finrank (ZMod p) S₂) * p ^ d))
          ≤ 1 + (p ^ (n - k - d) - 1 + Module.finrank (ZMod p) S₁ +
              ((p ^ d - 1 +
                (Module.finrank (ZMod p) S₂ - Module.finrank (ZMod p) S₁) * p ^ d) +
                (k - Module.finrank (ZMod p) S₂) * p ^ d)) :=
            Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right hcost₂_le' _) _) _
        _ = (1 + (p ^ (n - k - d) - 1)) + (p ^ d - 1) +
              (Module.finrank (ZMod p) S₁ +
                ((Module.finrank (ZMod p) S₂ - Module.finrank (ZMod p) S₁) +
                  (k - Module.finrank (ZMod p) S₂)) * p ^ d) := by
            ring
        _ = p ^ (n - k - d) + (p ^ d - 1) +
              (Module.finrank (ZMod p) S₁ + (k - Module.finrank (ZMod p) S₁) * p ^ d) := by
            rw [Nat.add_sub_of_le hpow1_pos, hsum_mid]
        _ ≤ p ^ (n - k - d) + p ^ d +
              (Module.finrank (ZMod p) S₁ * p ^ d + (k - Module.finrank (ZMod p) S₁) * p ^ d) :=
            Nat.add_le_add (Nat.add_le_add_left (Nat.sub_le _ _) _) (Nat.add_le_add_right hk₁_mul _)
        _ = p ^ (n - k - d) + (k + 1) * p ^ d := by
            rw [hk_mul]
            ring

/-- Classical deterministic query-complexity upper bound (Theorem ,
`GSP_new.tex:223-226`, `GSP_new.tex:649-651`, analysis at `GSP_new.tex:796-821`): for prime $p$
and $1 \le k < n$, instantiating `findSTree` (Algorithm ) with $d = 0$ when
$p^{n - k} \le k$ and integer floor $d = \lfloor (n - k - \lfloor \log_p k \rfloor) / 2 \rfloor$
otherwise yields a deterministic decision tree solving $\mathsf{GSP}(p, n, k)$ over any
codomain $X$ in at most $3\sqrt{p}\max\{k, \sqrt{k \cdot p^{n - k}}\}$ queries (where
$3\sqrt{p} = O(1)$ for fixed prime $p$). -/
theorem th_upper {p n k : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hkn : k < n) (X : Type*) :
    ∃ T : QueryComplexity.DTree (Fin n → ZMod p) X (Submodule (ZMod p) (Fin n → ZMod p)),
      SolvesGSPDet p n k X T ∧
      ∀ f, HasGSPPromise p n k f →
        (T.cost f : ℝ) ≤
          3 * Real.sqrt p * max (k : ℝ) (Real.sqrt ((k : ℝ) * (p : ℝ) ^ (n - k))) := by
  let d : ℕ := if p ^ (n - k) ≤ k then 0 else (n - k - Nat.log p k) / 2
  have hp_gt1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hpr_ge1 : (1 : ℝ) ≤ Real.sqrt (p : ℝ) := by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (p : ℝ) := Real.sqrt_le_sqrt (by linarith)
  have hd_le : d ≤ n - k := by
    dsimp only [d]
    split_ifs
    · exact Nat.zero_le _
    · exact (Nat.div_le_self _ 2).trans (Nat.sub_le _ _)
  refine ⟨findSTree p n k d X, ?_, ?_⟩
  · intro S f hf
    exact (findSTree_spec X (Nat.le_of_lt hkn) hd_le hf).1
  · rintro f ⟨S, hf⟩
    have hcost_nat := (findSTree_spec X (Nat.le_of_lt hkn) hd_le hf).2
    have hcost_real : ((findSTree p n k d X).cost f : ℝ) ≤
        (p : ℝ) ^ (n - k - d) + ((k : ℝ) + 1) * (p : ℝ) ^ d := by
      exact_mod_cast hcost_nat
    by_cases hcase : p ^ (n - k) ≤ k
    · have hd0 : d = 0 := by simp only [d, hcase, ↓reduceIte]
      have hcost_case : ((findSTree p n k d X).cost f : ℝ) ≤ (p : ℝ) ^ (n - k) + (k : ℝ) + 1 := by
        simpa only [hd0, Nat.sub_zero, pow_zero, mul_one, add_assoc] using hcost_real
      have hpow_le : (p : ℝ) ^ (n - k) ≤ (k : ℝ) := by exact_mod_cast hcase
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      calc ((findSTree p n k d X).cost f : ℝ)
          ≤ 3 * (k : ℝ) := by linarith
        _ = 3 * 1 * (k : ℝ) := by ring
        _ ≤ 3 * Real.sqrt p * (k : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpr_ge1 (by norm_num))
              (Nat.cast_nonneg k)
        _ ≤ 3 * Real.sqrt p * max (k : ℝ) (Real.sqrt ((k : ℝ) * (p : ℝ) ^ (n - k))) :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    · have hk_lt : k < p ^ (n - k) := Nat.lt_of_not_ge hcase
      have hd_eq : d = (n - k - Nat.log p k) / 2 := by simp only [d, hcase, ↓reduceIte]
      set L := Nat.log p k
      have hk_ne : k ≠ 0 := by omega
      have hlog_le : p ^ L ≤ k := Nat.pow_log_le_self p hk_ne
      have hlt_log_succ : k < p ^ (L + 1) := Nat.lt_pow_succ_log_self hp_gt1 k
      have hL_lt : L < n - k := by
        have hpow_lt : p ^ L < p ^ (n - k) := lt_of_le_of_lt hlog_le hk_lt
        exact (Nat.pow_lt_pow_iff_right hp_gt1).mp hpow_lt
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
      have htarget_nn : 0 ≤ (p : ℝ) * ((k : ℝ) * (p : ℝ) ^ (n - k)) := by positivity
      have hsq_first : ((p : ℝ) ^ (n - k - d)) ^ 2 ≤ (p : ℝ) * ((k : ℝ) * (p : ℝ) ^ (n - k)) := by
        have hexp : 2 * (n - k - d) ≤ n - k + L + 1 := by omega
        have hpow_mono : p ^ (2 * (n - k - d)) ≤ p ^ (n - k + L + 1) :=
          Nat.pow_le_pow_right hp_gt1.le hexp
        have hpow_real : ((p : ℝ) ^ (n - k - d)) ^ 2 ≤ (p : ℝ) ^ (n - k + L + 1) := by
          have h1 : ((p : ℝ) ^ (n - k - d)) ^ 2 = ((p ^ (2 * (n - k - d)) : ℕ) : ℝ) := by
            rw [Nat.cast_pow, ← pow_mul, mul_comm]
          rw [h1]
          exact_mod_cast hpow_mono
        have hlog_real : (p : ℝ) ^ L ≤ (k : ℝ) := by exact_mod_cast hlog_le
        calc ((p : ℝ) ^ (n - k - d)) ^ 2
            ≤ (p : ℝ) ^ (n - k + L + 1) := hpow_real
          _ = (p : ℝ) * ((p : ℝ) ^ L * (p : ℝ) ^ (n - k)) := by ring
          _ ≤ (p : ℝ) * ((k : ℝ) * (p : ℝ) ^ (n - k)) := by gcongr
      have hfirst : (p : ℝ) ^ (n - k - d) ≤
          Real.sqrt (p : ℝ) * Real.sqrt ((k : ℝ) * (p : ℝ) ^ (n - k)) := by
        rw [← Real.sqrt_mul hp_pos.le, Real.le_sqrt (by positivity) htarget_nn]
        exact hsq_first
      have hsq_second : ((k : ℝ) * (p : ℝ) ^ d) ^ 2 ≤
          (p : ℝ) * ((k : ℝ) * (p : ℝ) ^ (n - k)) := by
        have hexp : 2 * d ≤ n - k - L := by omega
        have hpow_mono : p ^ (2 * d) ≤ p ^ (n - k - L) :=
          Nat.pow_le_pow_right hp_gt1.le hexp
        have hpow_real : ((p : ℝ) ^ d) ^ 2 ≤ (p : ℝ) ^ (n - k - L) := by
          have h1 : ((p : ℝ) ^ d) ^ 2 = ((p ^ (2 * d) : ℕ) : ℝ) := by
            rw [Nat.cast_pow, ← pow_mul, mul_comm]
          rw [h1]
          exact_mod_cast hpow_mono
        have hlt_real : (k : ℝ) ≤ (p : ℝ) ^ (L + 1) := by exact_mod_cast hlt_log_succ.le
        have hsplit : (p : ℝ) ^ (L + 1) * (p : ℝ) ^ (n - k - L) =
            (p : ℝ) * (p : ℝ) ^ (n - k) := by
          rw [← pow_add, show L + 1 + (n - k - L) = (n - k) + 1 by omega, pow_succ']
        calc ((k : ℝ) * (p : ℝ) ^ d) ^ 2
            = (k : ℝ) * ((k : ℝ) * ((p : ℝ) ^ d) ^ 2) := by ring
          _ ≤ (k : ℝ) * ((p : ℝ) ^ (L + 1) * (p : ℝ) ^ (n - k - L)) := by gcongr
          _ = (p : ℝ) * ((k : ℝ) * (p : ℝ) ^ (n - k)) := by rw [hsplit]; ring
      have hsecond : (k : ℝ) * (p : ℝ) ^ d ≤
          Real.sqrt (p : ℝ) * Real.sqrt ((k : ℝ) * (p : ℝ) ^ (n - k)) := by
        rw [← Real.sqrt_mul hp_pos.le, Real.le_sqrt (by positivity) htarget_nn]
        exact hsq_second
      have hk_plus1 : (k : ℝ) + 1 ≤ 2 * (k : ℝ) := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      have hsecond' : ((k : ℝ) + 1) * (p : ℝ) ^ d ≤
          2 * (Real.sqrt (p : ℝ) * Real.sqrt ((k : ℝ) * (p : ℝ) ^ (n - k))) := by
        calc ((k : ℝ) + 1) * (p : ℝ) ^ d
            ≤ (2 * (k : ℝ)) * (p : ℝ) ^ d := by gcongr
          _ = 2 * ((k : ℝ) * (p : ℝ) ^ d) := by ring
          _ ≤ 2 * (Real.sqrt (p : ℝ) * Real.sqrt ((k : ℝ) * (p : ℝ) ^ (n - k))) := by gcongr
      calc ((findSTree p n k d X).cost f : ℝ)
          ≤ (p : ℝ) ^ (n - k - d) + ((k : ℝ) + 1) * (p : ℝ) ^ d := hcost_real
        _ ≤ 3 * (Real.sqrt (p : ℝ) * Real.sqrt ((k : ℝ) * (p : ℝ) ^ (n - k))) := by linarith
        _ = 3 * Real.sqrt (p : ℝ) * Real.sqrt ((k : ℝ) * (p : ℝ) ^ (n - k)) := by ring
        _ ≤ 3 * Real.sqrt (p : ℝ) * max (k : ℝ) (Real.sqrt ((k : ℝ) * (p : ℝ) ^ (n - k))) :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)

end MainAlgorithm

section ConcreteWitness

/-- Intended-domain joint non-vacuity witness for `Papers.arxiv_1907_07367.findSTree`
(Algorithm , `GSP_new.tex:727-746`) and `Papers.arxiv_1907_07367.th_upper`
(Theorem , `GSP_new.tex:223-226`, `GSP_new.tex:649-651`) on the $4$-bit binary
oracle `example1Func` ($p = 2, n = 4, k = 2$): both $d = 1$ and the integer-floor threshold
$d = 0$ solve `example1Func` exactly as `example1Subgroup`, with query costs satisfying
$p^{n - k - d} + (k + 1) p^d$ and the $3\sqrt{p}\max\{k, \sqrt{k \cdot p^{n - k}}\}$ bound. -/
theorem findSTree_example1_witness :
    let d_opt : ℕ := if 2 ^ (4 - 2) ≤ 2 then 0 else (4 - 2 - Nat.log 2 2) / 2
    IsGSPFunction 2 4 2 example1Subgroup example1Func ∧
      (findSTree 2 4 2 1 (Fin 4 → ZMod 2)).eval example1Func = example1Subgroup ∧
      (findSTree 2 4 2 1 (Fin 4 → ZMod 2)).cost example1Func ≤ 8 ∧
      (findSTree 2 4 2 d_opt (Fin 4 → ZMod 2)).eval example1Func = example1Subgroup ∧
      (findSTree 2 4 2 d_opt (Fin 4 → ZMod 2)).cost example1Func ≤ 7 ∧
      ((findSTree 2 4 2 d_opt (Fin 4 → ZMod 2)).cost example1Func : ℝ) ≤
        3 * Real.sqrt 2 * max (2 : ℝ) (Real.sqrt ((2 : ℝ) * (2 : ℝ) ^ (4 - 2))) := by
  intro d_opt
  have hd_opt_val : d_opt = 0 := by
    have hlog : Nat.log 2 2 = 1 := by decide
    simp [d_opt, hlog]
  have h1 := findSTree_spec (p := 2) (n := 4) (k := 2) (d := 1) (Fin 4 → ZMod 2)
    (by decide) (by decide) isGSPFunction_example1
  have h0 := findSTree_spec (p := 2) (n := 4) (k := 2) (d := d_opt) (Fin 4 → ZMod 2)
    (by decide) (by rw [hd_opt_val]; decide) isGSPFunction_example1
  have h8 : 2 ^ (4 - 2 - 1) + (2 + 1) * 2 ^ 1 = 8 := by decide
  have h7 : 2 ^ (4 - 2 - d_opt) + (2 + 1) * 2 ^ d_opt = 7 := by
    rw [hd_opt_val]; decide
  have hcost_real : ((findSTree 2 4 2 d_opt (Fin 4 → ZMod 2)).cost example1Func : ℝ) ≤
      3 * Real.sqrt 2 * max (2 : ℝ) (Real.sqrt ((2 : ℝ) * (2 : ℝ) ^ (4 - 2))) := by
    have hle7 : ((findSTree 2 4 2 d_opt (Fin 4 → ZMod 2)).cost example1Func : ℝ) ≤ 7 := by
      exact_mod_cast h0.2.trans_eq h7
    have hmax : (2 : ℝ) * Real.sqrt 2 ≤
        max (2 : ℝ) (Real.sqrt ((2 : ℝ) * (2 : ℝ) ^ (4 - 2))) := by
      refine le_max_of_le_right ?_
      rw [show (2 : ℝ) * (2 : ℝ) ^ (4 - 2) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    calc ((findSTree 2 4 2 d_opt (Fin 4 → ZMod 2)).cost example1Func : ℝ)
        ≤ 7 := hle7
      _ ≤ 12 := by norm_num
      _ = 3 * 2 * (2 : ℝ) := by norm_num
      _ = 3 * (Real.sqrt 2 * (2 * Real.sqrt 2)) := by
          rw [show Real.sqrt 2 * (2 * Real.sqrt 2) = 2 * (Real.sqrt 2 * Real.sqrt 2) by ring,
            Real.mul_self_sqrt (by norm_num)]
          norm_num
      _ = 3 * Real.sqrt 2 * (2 * Real.sqrt 2) := by ring
      _ ≤ 3 * Real.sqrt 2 * max (2 : ℝ) (Real.sqrt ((2 : ℝ) * (2 : ℝ) ^ (4 - 2))) := by
          gcongr
  exact ⟨isGSPFunction_example1, h1.1, h1.2.trans_eq h8, h0.1, h0.2.trans_eq h7, hcost_real⟩

end ConcreteWitness

end Papers.arxiv_1907_07367

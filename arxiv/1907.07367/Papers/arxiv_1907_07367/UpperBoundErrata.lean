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

public import Papers.arxiv_1907_07367.FindGroup

/-!
# Query-Count Counterexample for `findGroup` in Generalized Simon's Problem

This module formalizes a concrete counterexample on genuine carriers refuting the exact-equality
claim in the $A \neq \{0^n\}$ case of the `findGroup` query-complexity lemma in Ye, Huang, Li, and
Wang, *Query complexity of generalized Simon's problem* (`arXiv:1907.07367v6`,
`GSP_new.tex:700-713`) under standard Lean axioms.

## Main results

- `Papers.arxiv_1907_07367.erratum_lemma_querytime_witness`: concrete $\mathsf{GSP}(3, 3, 1)$
  instance at $d = 1$ with $A \neq \bot$, $A \sqcap S = \bot$, $S_1 = \bot$, and exact $A$-only
  initial cache satisfying every hypothesis and postcondition of
  `Papers.arxiv_1907_07367.findGroupTree_spec`, with $k_1 = 0$, $k_2 = 1$, and actual query cost
  $3 < 4 = 3^1 - 1 + (1 - 0)(3^1 - 3^0)$ (matching the upper bound
  `Papers.arxiv_1907_07367.lemma_querytime_ne_bot`).
- `Papers.arxiv_1907_07367.not_lemma_querytime_ne_bot_eq`: direct negation of the claimed exact
  equality $p^d - 1 + (k_2 - k_1)(p^d - p^{d - 1})$ for $A \neq \bot$ under all standing and local
  hypotheses.

## Source correspondence

- `GSP_new.tex` (`arXiv:1907.07367v6`):
  - Algorithm  (`GSP_new.tex:667-692`) and Lemma
    (`GSP_new.tex:700-713`): `Papers.arxiv_1907_07367.erratum_lemma_querytime_witness`,
    `Papers.arxiv_1907_07367.not_lemma_querytime_ne_bot_eq`.

## Formalization notes

- In `arXiv:1907.07367v6` (`GSP_new.tex:700-703`), Lemma  states:
  *"In Algorithm \ref{al:findGroup}, suppose $rank(S_i) = k_i$ for $i = 1, 2$. If
  $A \neq \{0^n\}$, the number of queries is $p^d - 1 + (k_2 - k_1)\cdot(p^d - p^{d - 1})$. If
  $A = \{0^n\}$, the number of queries is at most $p^d - 1 + (k_2 - k_1)$."*
- While the proof at `GSP_new.tex:709` correctly derives an upper bound
  $\le p^d - 1 + (k_2 - k_1)(p^d - p^{d - 1})$ for $A \neq \{0^n\}$ (formalized in
  `Papers.arxiv_1907_07367.lemma_querytime_ne_bot`), the exact equality printed in the lemma
  statement fails whenever an inner-loop expansion (Step 9) occurs with $p^d - p^{d - 1} > 1$:
  each inner-loop expansion costs only $1$ extra query rather than $p^d - p^{d - 1}$.
- At $(p, n, k, d) = (3, 3, 1, 1)$ with $A = \mathrm{span}\{e_0\}$, $S_1 = \bot$, and $S$ spanned
  by the first inner-loop query vector $u_1 \notin A$, Step 9 fires after $1$ query and expands
  $S_2 = S$, the second inner-loop query $u_2 \notin S \sqcup A$ and Step 12 query $2 u_2$
  complete the outer loop with no Step 14 collision, giving $3$ total queries instead of $4$.
-/

public section

namespace Papers.arxiv_1907_07367

open PaperLib.QueryComplexity

section LemmaQuerytimeCounterexample

private lemma pickFreshVec_isSome_of_lt {p n : ℕ} [Fact p.Prime]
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

private lemma card_outerToQuery_eq {p n d : ℕ} [Fact p.Prime]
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
  have hu_notMem : u ∉ Finset.univ.filter (· ∈ B') := by simpa using hu
  rw [outerToQuery_def, Finset.card_sdiff_of_subset hsub, Finset.card_insert_of_notMem hu_notMem,
    hcard_V, hcard_V, hBnew_rank, hB']
  omega

private lemma cacheValid_outerToQuery {p n : ℕ} [Fact p.Prime] {X : Type*}
    {A B' : Submodule (ZMod p) (Fin n → ZMod p)} {f : (Fin n → ZMod p) → X}
    {cache : (Fin n → ZMod p) → Option X} (hcache : CacheValid f cache ((A : Set _) ∪ (B' : Set _)))
    (u : Fin n → ZMod p) :
    CacheValid f ((queryFinsetTree (outerToQuery B' u).toList
        (fun y ↦ if y = u then some (f u) else cache y)).eval f)
      ((A : Set _) ∪ ((B' ⊔ (ZMod p ∙ u) : Submodule (ZMod p) _) : Set _)) := by
  classical
  have hcache_u : CacheValid f (fun y ↦ if y = u then some (f u) else cache y)
      (insert u ((A : Set _) ∪ (B' : Set _))) :=
    cacheValid_insert hcache u
  refine (cacheValid_queryFinsetTree hcache_u (outerToQuery B' u).toList).mono ?_
  intro y hy
  rcases hy with hyA | hyBnew
  · exact Or.inl (Set.mem_insert_of_mem u (Or.inl hyA))
  · by_cases hyu : y = u
    · rw [hyu]
      exact Or.inl (Set.mem_insert u _)
    · by_cases hyB' : y ∈ B'
      · exact Or.inl (Set.mem_insert_of_mem u (Or.inr hyB'))
      · refine Or.inr ?_
        rw [Set.mem_ofPred_eq, Finset.mem_toList, outerToQuery_def, Finset.mem_sdiff,
          Finset.mem_filter, Finset.mem_insert, Finset.mem_filter]
        exact ⟨⟨Finset.mem_univ _, hyBnew⟩, by simp [hyu, hyB']⟩

private lemma findOuterCollision_eq_none {p n : ℕ} [Fact p.Prime] {X : Type*}
    {A B_new : Submodule (ZMod p) (Fin n → ZMod p)} {cache : (Fin n → ZMod p) → Option X}
    (h : ∀ a ∈ A, ∀ b ∈ B_new, b ≠ 0 → cache a ≠ cache b) :
    findOuterCollision A B_new cache = none := by
  classical
  rw [findOuterCollision_def]
  have hex : ¬ ∃ a ∈ A, ∃ b ∈ B_new, b ≠ 0 ∧ cache a = cache b :=
    fun ⟨a, ha, b, hb, hb0, hcab⟩ ↦ h a ha b hb hb0 hcab
  simp [hex]

private lemma erratum_lemma_querytime_witness_aux (X : Type*) [Fintype X]
    (hX : 3 ^ (3 - 1) ≤ Fintype.card X) :
    ∃ (A S : Submodule (ZMod 3) (Fin 3 → ZMod 3))
      (f : (Fin 3 → ZMod 3) → X)
      (cache₀ : (Fin 3 → ZMod 3) → Option X),
      A ≠ ⊥ ∧
      Module.finrank (ZMod 3) A = 1 ∧
      A ⊓ S = ⊥ ∧
      Module.finrank (ZMod 3) A + 1 ≤ 3 - 1 ∧
      (⊥ : Submodule (ZMod 3) (Fin 3 → ZMod 3)) ≤ S ∧
      IsGSPFunction 3 3 1 S f ∧
      CacheValid f cache₀ ((A : Set (Fin 3 → ZMod 3)) ∪ {0}) ∧
      (∀ x, (x ∈ A → cache₀ x = some (f x)) ∧ (x ∉ A → cache₀ x = none)) ∧
      let res := (findGroupTree 3 3 1 X A ⊥ cache₀ 1).eval f
      let k₁ := Module.finrank (ZMod 3) (⊥ : Submodule (ZMod 3) (Fin 3 → ZMod 3))
      let k₂ := Module.finrank (ZMod 3) res.2.1
      let cost := (findGroupTree 3 3 1 X A ⊥ cache₀ 1).cost f
      Module.finrank (ZMod 3) res.1 = 1 ∧
      A ⊓ res.1 = ⊥ ∧
      (A ⊔ res.1) ⊓ S = ⊥ ∧
      res.2.1 = S ∧
      CacheValid f res.2.2 ((A : Set (Fin 3 → ZMod 3)) ∪ (res.1 : Set (Fin 3 → ZMod 3))) ∧
      k₁ = 0 ∧
      k₂ = 1 ∧
      cost = 3 ∧
      cost < 3 ^ 1 - 1 + (k₂ - k₁) * (3 ^ 1 - 3 ^ (1 - 1)) ∧
      cost ≠ 3 ^ 1 - 1 + (k₂ - k₁) * (3 ^ 1 - 3 ^ (1 - 1)) := by
  classical
  let a₀ : Fin 3 → ZMod 3 := Pi.single 0 1
  have ha₀_ne : a₀ ≠ 0 := fun h ↦
    (by decide : (1 : ZMod 3) ≠ 0) (by simpa [a₀] using congr_fun h 0)
  let A : Submodule (ZMod 3) (Fin 3 → ZMod 3) := ZMod 3 ∙ a₀
  have hA_rk : Module.finrank (ZMod 3) A = 1 := finrank_span_singleton ha₀_ne
  have hA_ne_bot : A ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hA_rk; omega
  have hlt_A :
      Module.finrank (ZMod 3) ↥((⊥ : Submodule (ZMod 3) (Fin 3 → ZMod 3)) ⊔ A ⊔ ⊥) < 3 := by
    rw [bot_sup_eq, sup_bot_eq, hA_rk]
    decide
  obtain ⟨u₁, hu₁_pick, hu₁⟩ := pickFreshVec_isSome_of_lt hlt_A
  have hu₁_A : u₁ ∉ A := by simpa only [bot_sup_eq, sup_bot_eq] using hu₁
  have hu₁_ne : u₁ ≠ 0 := fun h ↦ hu₁_A (h ▸ A.zero_mem)
  let S : Submodule (ZMod 3) (Fin 3 → ZMod 3) := ZMod 3 ∙ u₁
  have hS_rk : Module.finrank (ZMod 3) S = 1 := finrank_span_singleton hu₁_ne
  have hAS : A ⊓ S = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxA, hxS⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxS
    by_cases hc : c = 0
    · subst hc
      simp
    · exfalso
      exact hu₁_A (by simpa only [inv_smul_smul₀ hc] using A.smul_mem c⁻¹ hxA)
  have hS_step9 : (⊥ : Submodule (ZMod 3) (Fin 3 → ZMod 3)) ⊔ (ZMod 3 ∙ (0 - u₁)) = S := by
    rw [bot_sup_eq, zero_sub]
    refine Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        (S.neg_mem (Submodule.mem_span_singleton_self u₁)))) ?_
    rw [finrank_span_singleton (neg_ne_zero.mpr hu₁_ne), hS_rk]
  have hlt_SA : Module.finrank (ZMod 3) ↥(S ⊔ A ⊔ ⊥) < 3 := by
    rw [sup_bot_eq]
    calc Module.finrank (ZMod 3) ↥(S ⊔ A)
        ≤ Module.finrank (ZMod 3) S + Module.finrank (ZMod 3) A :=
          Submodule.finrank_add_le_finrank_add_finrank _ _
      _ < 3 := by rw [hS_rk, hA_rk]; decide
  obtain ⟨u₂, hu₂_pick, hu₂⟩ := pickFreshVec_isSome_of_lt hlt_SA
  have hu₂_SA : u₂ ∉ S ⊔ A := by simpa only [sup_bot_eq] using hu₂
  have hu₂_not_bot : u₂ ∉ (⊥ : Submodule (ZMod 3) (Fin 3 → ZMod 3)) := fun h ↦
    hu₂_SA ((Submodule.mem_bot (ZMod 3)).mp h ▸ (S ⊔ A).zero_mem)
  obtain ⟨f, hf⟩ := (exists_isGSPFunction_iff (X := X) hS_rk).mpr hX
  let cache₀ : (Fin 3 → ZMod 3) → Option X := fun x ↦ if x ∈ A then some (f x) else none
  have hcache₀_exact : ∀ x, (x ∈ A → cache₀ x = some (f x)) ∧ (x ∉ A → cache₀ x = none) :=
    fun x ↦ ⟨fun h ↦ by simp [cache₀, h], fun h ↦ by simp [cache₀, h]⟩
  have hcache₀_valid : CacheValid f cache₀ ((A : Set (Fin 3 → ZMod 3)) ∪ {0}) := by
    intro x hx
    rcases hx with hxA | hx0
    · exact (hcache₀_exact x).1 hxA
    · rw [Set.mem_singleton_iff.mp hx0]
      exact (hcache₀_exact 0).1 A.zero_mem
  have hcache₀_bot : CacheValid f cache₀
      ((A : Set (Fin 3 → ZMod 3)) ∪ ((⊥ : Submodule (ZMod 3) (Fin 3 → ZMod 3)) : Set _)) := by
    refine hcache₀_valid.mono ?_
    intro x hx
    rcases hx with hxA | hxbot
    · exact Or.inl hxA
    · exact Or.inr ((Submodule.mem_bot (ZMod 3)).mp hxbot)
  have hinner_col : findInnerCollision (⊥ : Submodule (ZMod 3) (Fin 3 → ZMod 3)) cache₀ (f u₁) =
      some 0 := by
    rw [findInnerCollision_def]
    have hf0u₁ : f 0 = f u₁ := (hf.eq_iff 0 u₁).mpr (by
      rw [zero_sub]
      exact S.neg_mem (Submodule.mem_span_singleton_self u₁))
    have hex : ∃ b ∈ (⊥ : Submodule (ZMod 3) (Fin 3 → ZMod 3)), cache₀ b = some (f u₁) :=
      ⟨0, Submodule.zero_mem _, by rw [(hcache₀_exact 0).1 A.zero_mem, hf0u₁]⟩
    simp only [hex, ↓reduceDIte]
    exact congrArg some ((Submodule.mem_bot (ZMod 3)).mp (Classical.choose_spec hex).1)
  let cache₁ : (Fin 3 → ZMod 3) → Option X := fun y ↦ if y = u₁ then some (f u₁) else cache₀ y
  let cache₂ : (Fin 3 → ZMod 3) → Option X := fun y ↦ if y = u₂ then some (f u₂) else cache₁ y
  have hinner_eval : (findGroupInnerLoop 3 3 X A ⊥ ⊥ cache₀ 1).eval f = (u₂, S, cache₂) := by
    rw [findGroupInnerLoop_succ, hu₁_pick]
    dsimp only [QueryComplexity.DTree.eval_node]
    rw [hinner_col]
    dsimp only
    rw [hS_step9, findGroupInnerLoop_zero, hu₂_pick]
    rfl
  have hinner_cost : (findGroupInnerLoop 3 3 X A ⊥ ⊥ cache₀ 1).cost f = 2 := by
    rw [findGroupInnerLoop_succ, hu₁_pick]
    dsimp only [QueryComplexity.DTree.cost_node]
    rw [hinner_col]
    dsimp only
    rw [hS_step9, findGroupInnerLoop_zero, hu₂_pick]
    rfl
  have hcard_outer :
      (outerToQuery (⊥ : Submodule (ZMod 3) (Fin 3 → ZMod 3)) u₂).card = 1 := by
    simpa using card_outerToQuery_eq (finrank_bot (ZMod 3) _) hu₂_not_bot
  let B_new : Submodule (ZMod 3) (Fin 3 → ZMod 3) := ⊥ ⊔ (ZMod 3 ∙ u₂)
  let cache_B := (queryFinsetTree (outerToQuery ⊥ u₂).toList cache₂).eval f
  have hcache₁ : CacheValid f cache₁
      ((A : Set (Fin 3 → ZMod 3)) ∪ ((⊥ : Submodule (ZMod 3) (Fin 3 → ZMod 3)) : Set _)) :=
    (cacheValid_insert hcache₀_bot u₁).mono (Set.subset_insert u₁ _)
  have hcache_B : CacheValid f cache_B ((A : Set (Fin 3 → ZMod 3)) ∪ (B_new : Set _)) :=
    cacheValid_outerToQuery hcache₁ u₂
  have houter_none : findOuterCollision A B_new cache_B = none := by
    refine findOuterCollision_eq_none fun a ha b hb hb0 hcab ↦ ?_
    rw [hcache_B.apply (Or.inl ha), hcache_B.apply (Or.inr hb)] at hcab
    have habS : a - b ∈ S := (hf.eq_iff a b).mp (Option.some.inj hcab)
    have hb_span : b ∈ ZMod 3 ∙ u₂ := by simpa only [B_new, bot_sup_eq] using hb
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hb_span
    have hc_ne : c ≠ 0 := fun hc0 ↦ by
      rw [hc0, zero_smul] at hc
      exact hb0 hc.symm
    have hcu₂ : c • u₂ ∈ S ⊔ A := by
      have heq : c • u₂ = a - (a - b) := by rw [hc, sub_sub_cancel]
      rw [heq]
      exact Submodule.sub_mem _ (Submodule.mem_sup_right ha) (Submodule.mem_sup_left habS)
    exact hu₂_SA (by simpa only [inv_smul_smul₀ hc_ne] using (S ⊔ A).smul_mem c⁻¹ hcu₂)
  have houter_eval : (findGroupOuterLoop 3 3 1 X A ⊥ ⊥ cache₀ 1).eval f = (B_new, S, cache_B) := by
    rw [findGroupOuterLoop_def, eval_dtreeBind, hinner_eval]
    dsimp only
    rw [eval_dtreeBind, houter_none]
    rfl
  have houter_cost : (findGroupOuterLoop 3 3 1 X A ⊥ ⊥ cache₀ 1).cost f = 3 := by
    rw [findGroupOuterLoop_def, cost_dtreeBind, hinner_eval, hinner_cost]
    dsimp only
    rw [cost_dtreeBind, houter_none, QueryComplexity.DTree.cost_leaf, add_zero,
      cost_queryFinsetTree, Finset.length_toList, hcard_outer]
  have htree_eval : (findGroupTree 3 3 1 X A ⊥ cache₀ 1).eval f = (B_new, S, cache_B) := by
    rw [findGroupTree_succ, findGroupTree_zero, eval_dtreeBind]
    dsimp only [QueryComplexity.DTree.eval_leaf]
    rw [finrank_bot, Nat.sub_zero]
    exact houter_eval
  have htree_cost : (findGroupTree 3 3 1 X A ⊥ cache₀ 1).cost f = 3 := by
    rw [findGroupTree_succ, findGroupTree_zero, cost_dtreeBind]
    dsimp only [QueryComplexity.DTree.eval_leaf, QueryComplexity.DTree.cost_leaf]
    rw [zero_add, finrank_bot, Nat.sub_zero]
    exact houter_cost
  have hspec := findGroupTree_spec (d := 1) (X := X) hf bot_le hAS (by rw [hA_rk]) (by decide)
    hcache₀_valid
  rcases hspec with ⟨hB_rk, hAB, hABS, -, hcache_out, -, -, -⟩
  have hres_S : ((findGroupTree 3 3 1 X A ⊥ cache₀ 1).eval f).2.1 = S := by
    rw [htree_eval]
  have hk₁ : Module.finrank (ZMod 3) (⊥ : Submodule (ZMod 3) (Fin 3 → ZMod 3)) = 0 :=
    finrank_bot (ZMod 3) _
  have hk₂ : Module.finrank (ZMod 3) ((findGroupTree 3 3 1 X A ⊥ cache₀ 1).eval f).2.1 = 1 := by
    rw [hres_S, hS_rk]
  refine ⟨A, S, f, cache₀, hA_ne_bot, hA_rk, hAS, by rw [hA_rk], bot_le, hf, hcache₀_valid,
    hcache₀_exact, hB_rk, hAB, hABS, hres_S, hcache_out, hk₁, hk₂, htree_cost, ?_, ?_⟩
  · rw [htree_cost, hk₁, hk₂]
    decide
  · rw [htree_cost, hk₁, hk₂]
    decide

/-- Concrete $\mathsf{GSP}(3, 3, 1)$ counterexample at $d = 1$ refuting the exact query-count
equality $p^d - 1 + (k_2 - k_1)(p^d - p^{d - 1})$ for $A \neq \bot$ while satisfying every
hypothesis and postcondition of `Papers.arxiv_1907_07367.findGroupTree_spec`: with $A \neq \bot$,
$\dim A = 1$, $A \sqcap S = \bot$, $S_1 = \bot$, and an exact $A$-only initial cache,
`Papers.arxiv_1907_07367.findGroupTree` returns $S_2 = S$ ($k_1 = 0, k_2 = 1$) using $3$ oracle
queries, strictly fewer than $3^1 - 1 + (1 - 0)(3^1 - 3^0) = 4$. -/
theorem erratum_lemma_querytime_witness :
    ∃ (A S : Submodule (ZMod 3) (Fin 3 → ZMod 3))
      (f : (Fin 3 → ZMod 3) → (Fin 2 → ZMod 3))
      (cache₀ : (Fin 3 → ZMod 3) → Option (Fin 2 → ZMod 3)),
      A ≠ ⊥ ∧
      Module.finrank (ZMod 3) A = 1 ∧
      A ⊓ S = ⊥ ∧
      Module.finrank (ZMod 3) A + 1 ≤ 3 - 1 ∧
      (⊥ : Submodule (ZMod 3) (Fin 3 → ZMod 3)) ≤ S ∧
      IsGSPFunction 3 3 1 S f ∧
      CacheValid f cache₀ ((A : Set (Fin 3 → ZMod 3)) ∪ {0}) ∧
      (∀ x, (x ∈ A → cache₀ x = some (f x)) ∧ (x ∉ A → cache₀ x = none)) ∧
      let res := (findGroupTree 3 3 1 (Fin 2 → ZMod 3) A ⊥ cache₀ 1).eval f
      let k₁ := Module.finrank (ZMod 3) (⊥ : Submodule (ZMod 3) (Fin 3 → ZMod 3))
      let k₂ := Module.finrank (ZMod 3) res.2.1
      let cost := (findGroupTree 3 3 1 (Fin 2 → ZMod 3) A ⊥ cache₀ 1).cost f
      Module.finrank (ZMod 3) res.1 = 1 ∧
      A ⊓ res.1 = ⊥ ∧
      (A ⊔ res.1) ⊓ S = ⊥ ∧
      res.2.1 = S ∧
      CacheValid f res.2.2 ((A : Set (Fin 3 → ZMod 3)) ∪ (res.1 : Set (Fin 3 → ZMod 3))) ∧
      k₁ = 0 ∧
      k₂ = 1 ∧
      cost = 3 ∧
      cost < 3 ^ 1 - 1 + (k₂ - k₁) * (3 ^ 1 - 3 ^ (1 - 1)) ∧
      cost ≠ 3 ^ 1 - 1 + (k₂ - k₁) * (3 ^ 1 - 3 ^ (1 - 1)) :=
  erratum_lemma_querytime_witness_aux (Fin 2 → ZMod 3) (by simp)

/-- Direct negation of the universal exact-equality query count
$p^d - 1 + (k_2 - k_1)(p^d - p^{d - 1})$ for `Papers.arxiv_1907_07367.findGroupTree` in the
case $A \neq \bot$, retaining all standing and local hypotheses including an exact $A$-only
initial cache. -/
theorem not_lemma_querytime_ne_bot_eq.{u} :
    ¬ ∀ (p n k d : ℕ) [Fact p.Prime] (X : Type u)
      (S A S₁ : Submodule (ZMod p) (Fin n → ZMod p))
      (f : (Fin n → ZMod p) → X) (cache : (Fin n → ZMod p) → Option X),
      IsGSPFunction p n k S f → S₁ ≤ S → A ≠ ⊥ → A ⊓ S = ⊥ →
      Module.finrank (ZMod p) A + d ≤ n - k → k ≤ n → 1 ≤ d →
      CacheValid f cache ((A : Set (Fin n → ZMod p)) ∪ {0}) →
      (∀ x, (x ∈ A → cache x = some (f x)) ∧ (x ∉ A → cache x = none)) →
      let res := (findGroupTree p n k X A S₁ cache d).eval f
      (findGroupTree p n k X A S₁ cache d).cost f =
        p ^ d - 1 +
          (Module.finrank (ZMod p) res.2.1 - Module.finrank (ZMod p) S₁) *
            (p ^ d - p ^ (d - 1)) := by
  intro hall
  obtain ⟨A, S, f, cache₀, hA_ne, -, hAS, hdim, hbot_le, hf, hcache, hcache_exact,
    -, -, -, -, -, -, -, -, -, hne⟩ :=
    erratum_lemma_querytime_witness_aux (ULift.{u} (Fin 2 → ZMod 3)) (by simp)
  exact hne (hall 3 3 1 1 (ULift.{u} (Fin 2 → ZMod 3)) S A ⊥ f cache₀ hf hbot_le hA_ne hAS hdim
    (by decide) le_rfl hcache hcache_exact)

end LemmaQuerytimeCounterexample

end Papers.arxiv_1907_07367

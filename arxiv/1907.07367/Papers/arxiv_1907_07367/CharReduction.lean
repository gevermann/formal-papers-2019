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

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Ring

/-!
# Characteristic-Function Decision Tree Reduction for Generalized Simon's Problem

This module formalizes the reduction from deterministic decision trees solving generalized Simon's
problem $\mathsf{GSP}(p, n, k)$ to decision trees querying the subgroup characteristic function
$f_S : \mathbb{F}_p^n \to \mathrm{Bool}$, under standard Lean axioms. In `arXiv:1907.07367v6`
(`GSP_new.tex:493-581`), Ye, Huang, Li, and Wang prove  via a
Simon-style collision argument; this module provides the characteristic-function reduction used to
establish  (`Papers.arxiv_1907_07367.lemma_lower1_ran`).

## Main definitions

- `Papers.arxiv_1907_07367.charFunc`: Boolean characteristic function
  $f_S(x) = \mathbf{1}[x \in S]$ of a subspace $S \le \mathbb{F}_p^n$.
- `Papers.arxiv_1907_07367.simulateQuery`: coset-testing gadget simulating a single $f$-query
  via difference queries to $f_S$.
- `Papers.arxiv_1907_07367.compileTreeToChar`: compilation of any $\mathsf{GSP}$ decision tree
  $T$ into a decision tree querying $f_S$, parameterized by an ordering
  $\pi : \mathrm{Fin}\,|X| \simeq X$.

## Main results

- `Papers.arxiv_1907_07367.charFunc_eq_true_iff`,
  `Papers.arxiv_1907_07367.charFunc_eq_false_iff`,
  `Papers.arxiv_1907_07367.charFunc_zero`: membership characterization and value at $0$ for
  $f_S$.
- `Papers.arxiv_1907_07367.simulateQuery_nil`,
  `Papers.arxiv_1907_07367.simulateQuery_cons`,
  `Papers.arxiv_1907_07367.compileTreeToChar_leaf`,
  `Papers.arxiv_1907_07367.compileTreeToChar_node`: unfolding equations for the query simulator
  and tree compiler.
- `Papers.arxiv_1907_07367.compileTreeToChar_exists_cost_le`: soundness and quadratic cost bound
  $c(c - 1)/2$ on the compiled $f_S$-querying tree.
- `Papers.arxiv_1907_07367.compileTreeToChar_error_card_eq`: exact error-averaging bridge
  equating the error probability over uniformly random codomain permutations $\pi$ with the error
  probability of $T$ over uniformly random quotient embeddings
  $\sigma : (\mathbb{F}_p^n / S) \hookrightarrow X$.

## Source correspondence

- `GSP_new.tex` (`arXiv:1907.07367v6`):
  -  (`GSP_new.tex:493-581`, characteristic-function reduction used to
    establish `Papers.arxiv_1907_07367.lemma_lower1_ran`):
    `Papers.arxiv_1907_07367.charFunc`, `Papers.arxiv_1907_07367.simulateQuery`,
    `Papers.arxiv_1907_07367.compileTreeToChar`,
    `Papers.arxiv_1907_07367.compileTreeToChar_exists_cost_le`,
    `Papers.arxiv_1907_07367.compileTreeToChar_error_card_eq`.
-/

public section

namespace Papers.arxiv_1907_07367

open PaperLib.QueryComplexity

section CharFunctionReduction

variable {p n k : ℕ} [Fact p.Prime]

/-- Characteristic Boolean function $f_S(x) = \mathrm{decide}(x \in S)$ of a subspace
$S \le \mathbb{F}_p^n$. -/
noncomputable def charFunc (S : Submodule (ZMod p) (Fin n → ZMod p))
    (x : Fin n → ZMod p) : Bool := by
  classical
  exact decide (x ∈ S)

/-- Definitional equality for `Papers.arxiv_1907_07367.charFunc`. -/
lemma charFunc_def (S : Submodule (ZMod p) (Fin n → ZMod p)) (x : Fin n → ZMod p) :
    charFunc S x = by classical exact decide (x ∈ S) := by
  rfl

/-- `charFunc S x = true` if and only if $x \in S$. -/
@[simp, grind =]
lemma charFunc_eq_true_iff {S : Submodule (ZMod p) (Fin n → ZMod p)} {x : Fin n → ZMod p} :
    charFunc S x = true ↔ x ∈ S := by
  classical
  rw [charFunc_def, decide_eq_true_iff]

/-- `charFunc S x = false` if and only if $x \notin S$. -/
@[simp, grind =]
lemma charFunc_eq_false_iff {S : Submodule (ZMod p) (Fin n → ZMod p)} {x : Fin n → ZMod p} :
    charFunc S x = false ↔ x ∉ S := by
  classical
  rw [charFunc_def, decide_eq_false_iff_not]

/-- On any subgroup $S \le \mathbb{F}_p^n$, its characteristic function maps $0$ to `true`. -/
lemma charFunc_zero (S : Submodule (ZMod p) (Fin n → ZMod p)) :
    charFunc S (0 : Fin n → ZMod p) = true :=
  charFunc_eq_true_iff.mpr S.zero_mem

/-- Given an ordering `π : Fin (Fintype.card X) ≃ X` of the codomain `X`, a list `classes` of
distinct-coset query representatives `(q, val)` discovered so far, a new query point `x`, a
continuation `cont`, and the remaining `pending` list of previous representatives, builds a decision
tree querying `f_S(x - q)` for each `(q, val)` in `pending`. Upon a positive match it reuses `val`;
otherwise it assigns the next unused element `π ⟨classes.length, _⟩` from `π`. -/
noncomputable def simulateQuery {X : Type*} [Fintype X]
    (π : Fin (Fintype.card X) ≃ X)
    (classes : List ((Fin n → ZMod p) × X)) (x : Fin n → ZMod p)
    (cont : X → List ((Fin n → ZMod p) × X) →
      QueryComplexity.DTree (Fin n → ZMod p) Bool (Submodule (ZMod p) (Fin n → ZMod p))) :
    List ((Fin n → ZMod p) × X) →
      QueryComplexity.DTree (Fin n → ZMod p) Bool (Submodule (ZMod p) (Fin n → ZMod p))
  | [] =>
    if h : classes.length < Fintype.card X then
      let v := π ⟨classes.length, h⟩
      cont v (classes ++ [(x, v)])
    else
      .leaf ⊥
  | (q, val) :: rest =>
    .node (x - q) fun b ↦
      if b then cont val classes
      else simulateQuery π classes x cont rest

/-- Definitional unfolding lemma for `Papers.arxiv_1907_07367.simulateQuery`. -/
lemma simulateQuery_def {X : Type*} [Fintype X]
    (π : Fin (Fintype.card X) ≃ X)
    (classes : List ((Fin n → ZMod p) × X)) (x : Fin n → ZMod p)
    (cont : X → List ((Fin n → ZMod p) × X) →
      QueryComplexity.DTree (Fin n → ZMod p) Bool (Submodule (ZMod p) (Fin n → ZMod p)))
    (pending : List ((Fin n → ZMod p) × X)) :
    simulateQuery π classes x cont pending =
      match pending with
      | [] =>
        if h : classes.length < Fintype.card X then
          let v := π ⟨classes.length, h⟩
          cont v (classes ++ [(x, v)])
        else
          .leaf ⊥
      | (q, val) :: rest =>
        .node (x - q) fun b ↦
          if b then cont val classes
          else simulateQuery π classes x cont rest := by
  cases pending <;> rfl

/-- Unfolding lemma for `Papers.arxiv_1907_07367.simulateQuery` on an empty pending list. -/
@[simp, grind =]
lemma simulateQuery_nil {X : Type*} [Fintype X]
    (π : Fin (Fintype.card X) ≃ X)
    (classes : List ((Fin n → ZMod p) × X)) (x : Fin n → ZMod p)
    (cont : X → List ((Fin n → ZMod p) × X) →
      QueryComplexity.DTree (Fin n → ZMod p) Bool (Submodule (ZMod p) (Fin n → ZMod p))) :
    simulateQuery π classes x cont [] =
      if h : classes.length < Fintype.card X then
        let v := π ⟨classes.length, h⟩
        cont v (classes ++ [(x, v)])
      else
        .leaf ⊥ := by
  rfl

/-- Unfolding lemma for `Papers.arxiv_1907_07367.simulateQuery` on a cons pending list. -/
@[simp, grind =]
lemma simulateQuery_cons {X : Type*} [Fintype X]
    (π : Fin (Fintype.card X) ≃ X)
    (classes : List ((Fin n → ZMod p) × X)) (x q : Fin n → ZMod p) (val : X)
    (cont : X → List ((Fin n → ZMod p) × X) →
      QueryComplexity.DTree (Fin n → ZMod p) Bool (Submodule (ZMod p) (Fin n → ZMod p)))
    (rest : List ((Fin n → ZMod p) × X)) :
    simulateQuery π classes x cont ((q, val) :: rest) =
      .node (x - q) fun b ↦
        if b then cont val classes
        else simulateQuery π classes x cont rest := by
  rfl

/-- Compile any deterministic decision tree `T : DTree (Fin n → ZMod p) X O` into a decision tree
querying `f_S : (Fin n → ZMod p) → Bool`, parameterized by a permutation `π : Fin |X| ≃ X`
used to assign fresh distinct labels in order of coset discovery. -/
noncomputable def compileTreeToChar {X : Type*} [Fintype X]
    (π : Fin (Fintype.card X) ≃ X)
    (T : QueryComplexity.DTree (Fin n → ZMod p) X (Submodule (ZMod p) (Fin n → ZMod p)))
    (classes : List ((Fin n → ZMod p) × X)) :
    QueryComplexity.DTree (Fin n → ZMod p) Bool (Submodule (ZMod p) (Fin n → ZMod p)) :=
  match T with
  | .leaf out => .leaf out
  | .node x next =>
    simulateQuery π classes x
      (fun ans classes' ↦ compileTreeToChar π (next ans) classes') classes

/-- Definitional unfolding lemma for `Papers.arxiv_1907_07367.compileTreeToChar`. -/
lemma compileTreeToChar_def {X : Type*} [Fintype X]
    (π : Fin (Fintype.card X) ≃ X)
    (T : QueryComplexity.DTree (Fin n → ZMod p) X (Submodule (ZMod p) (Fin n → ZMod p)))
    (classes : List ((Fin n → ZMod p) × X)) :
    compileTreeToChar π T classes =
      match T with
      | .leaf out => .leaf out
      | .node x next =>
        simulateQuery π classes x
          (fun ans classes' ↦ compileTreeToChar π (next ans) classes') classes := by
  cases T <;> rfl

/-- Unfolding lemma at leaf for `Papers.arxiv_1907_07367.compileTreeToChar`. -/
@[simp, grind =]
lemma compileTreeToChar_leaf {X : Type*} [Fintype X]
    (π : Fin (Fintype.card X) ≃ X)
    (out : Submodule (ZMod p) (Fin n → ZMod p)) (classes : List ((Fin n → ZMod p) × X)) :
    compileTreeToChar π (.leaf out : QueryComplexity.DTree (Fin n → ZMod p) X
      (Submodule (ZMod p) (Fin n → ZMod p))) classes = .leaf out := by
  rfl

/-- Unfolding lemma at node for `Papers.arxiv_1907_07367.compileTreeToChar`. -/
@[simp, grind =]
lemma compileTreeToChar_node {X : Type*} [Fintype X]
    (π : Fin (Fintype.card X) ≃ X) (x : Fin n → ZMod p)
    (next : X → QueryComplexity.DTree (Fin n → ZMod p) X (Submodule (ZMod p) (Fin n → ZMod p)))
    (classes : List ((Fin n → ZMod p) × X)) :
    compileTreeToChar π (.node x next) classes =
      simulateQuery π classes x
        (fun ans classes' ↦ compileTreeToChar π (next ans) classes') classes := by
  rfl

/-- Representation invariant for a list of distinct-coset labeled pairs `(q, val)` relative to a
subspace $S$ and ordering $\pi$: distinct pairs lie in distinct $S$-cosets, their labels are the
first `classes.length` values of $\pi$, and their length is at most $p^{n - \dim S}$. -/
private def ClassesInv {X : Type*} [Fintype X] (π : Fin (Fintype.card X) ≃ X)
    (S : Submodule (ZMod p) (Fin n → ZMod p))
    (classes : List ((Fin n → ZMod p) × X)) : Prop :=
  (classes.map (fun qv ↦ Submodule.Quotient.mk (p := S) qv.1)).Nodup ∧
  classes.length ≤ p ^ (n - Module.finrank (ZMod p) S) ∧
  ∃ hlen : classes.length ≤ Fintype.card X,
    classes.map Prod.snd = List.ofFn fun i : Fin classes.length ↦ π (Fin.castLE hlen i)

private lemma classesInv_nil {X : Type*} [Fintype X] (π : Fin (Fintype.card X) ≃ X)
    (S : Submodule (ZMod p) (Fin n → ZMod p)) :
    ClassesInv (X := X) π S [] :=
  ⟨List.nodup_nil, Nat.zero_le _, Nat.zero_le _, rfl⟩

private lemma classesInv_snd_nodup {X : Type*} [Fintype X] {π : Fin (Fintype.card X) ≃ X}
    {S : Submodule (ZMod p) (Fin n → ZMod p)} {classes : List ((Fin n → ZMod p) × X)}
    (hinv : ClassesInv π S classes) : (classes.map Prod.snd).Nodup := by
  obtain ⟨_, _, hlen, hmap⟩ := hinv
  rw [hmap, List.nodup_ofFn]
  intro i j hij
  exact Fin.ext (congrArg Fin.val (Fin.castLE_injective hlen (π.injective hij)))

private lemma nodup_getElem_eq_of_mkQ_eq
    {S : Submodule (ZMod p) (Fin n → ZMod p)} {X : Type*}
    {l : List ((Fin n → ZMod p) × X)}
    (hnodup : (l.map (fun a ↦ Submodule.Quotient.mk (p := S) a.1)).Nodup)
    {ia ib : ℕ} (hia : ia < l.length) (hib : ib < l.length)
    (hq : Submodule.Quotient.mk (p := S) l[ia].1 = Submodule.Quotient.mk (p := S) l[ib].1) :
    ia = ib := by
  have hinj := List.nodup_iff_injective_getElem.mp hnodup
  have hlt1 : ia < (l.map (fun a ↦ Submodule.Quotient.mk (p := S) a.1)).length := by
    simpa using hia
  have hlt2 : ib < (l.map (fun a ↦ Submodule.Quotient.mk (p := S) a.1)).length := by
    simpa using hib
  have hget :
      (l.map (fun a ↦ Submodule.Quotient.mk (p := S) a.1))[ia] =
        (l.map (fun a ↦ Submodule.Quotient.mk (p := S) a.1))[ib] := by
    simpa using hq
  exact congrArg Fin.val (hinj (a₁ := ⟨ia, hlt1⟩) (a₂ := ⟨ib, hlt2⟩) hget)

omit [Fact p.Prime] in
private lemma nodup_getElem_eq_of_snd_eq
    {X : Type*} {l : List ((Fin n → ZMod p) × X)}
    (hnodup : (l.map Prod.snd).Nodup)
    {ia ib : ℕ} (hia : ia < l.length) (hib : ib < l.length)
    (hsnd : l[ia].2 = l[ib].2) :
    ia = ib := by
  have hinj := List.nodup_iff_injective_getElem.mp hnodup
  have hlt1 : ia < (l.map Prod.snd).length := by simpa using hia
  have hlt2 : ib < (l.map Prod.snd).length := by simpa using hib
  have hget : (l.map Prod.snd)[ia] = (l.map Prod.snd)[ib] := by simpa using hsnd
  exact congrArg Fin.val (hinj (a₁ := ⟨ia, hlt1⟩) (a₂ := ⟨ib, hlt2⟩) hget)

private lemma simulateQuery_eval_and_classes {X : Type*} [Fintype X]
    (π : Fin (Fintype.card X) ≃ X) (hX : p ^ (n - k) ≤ Fintype.card X)
    {S : Submodule (ZMod p) (Fin n → ZMod p)} (hS : Module.finrank (ZMod p) S = k)
    (classes : List ((Fin n → ZMod p) × X)) (hinv : ClassesInv π S classes)
    (x : Fin n → ZMod p) (pending : List ((Fin n → ZMod p) × X))
    (hsub : ∀ a ∈ pending, a ∈ classes)
    (hmiss : ∀ a ∈ classes, a ∉ pending → x - a.1 ∉ S)
    (cont : X → List ((Fin n → ZMod p) × X) →
      QueryComplexity.DTree (Fin n → ZMod p) Bool (Submodule (ZMod p) (Fin n → ZMod p))) :
    ∃ (ans : X) (classes' : List ((Fin n → ZMod p) × X)),
      (simulateQuery π classes x cont pending).eval (charFunc S) =
        (cont ans classes').eval (charFunc S) ∧
      ClassesInv π S classes' ∧
      classes'.length ≤ classes.length + 1 ∧
      (∀ a ∈ classes, a ∈ classes') ∧
      (∃ a ∈ classes', x - a.1 ∈ S ∧ a.2 = ans) ∧
      (∀ a ∈ classes', ∀ b ∈ classes', a.2 = b.2 ↔ a.1 - b.1 ∈ S) ∧
      ((simulateQuery π classes x cont pending).cost (charFunc S) ≤
        pending.length + (cont ans classes').cost (charFunc S)) := by
  have hnodup_v := classesInv_snd_nodup hinv
  induction pending with
  | nil =>
    have hcard_lt : classes.length < Fintype.card X := by
      have hsub_len : classes.length ≤ p ^ (n - k) := by
        simpa only [hS] using hinv.2.1
      by_contra hge
      have heq_len : classes.length = p ^ (n - k) := Nat.le_antisymm hsub_len (by omega)
      have hmap_len : (classes.map (fun a ↦ Submodule.Quotient.mk (p := S) a.1)).length =
          Fintype.card ((Fin n → ZMod p) ⧸ S) := by
        rw [List.length_map, heq_len, card_quotient_eq, hS]
      classical
      have htoFinset :
          (classes.map (fun a ↦ Submodule.Quotient.mk (p := S) a.1)).toFinset = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [List.toFinset_card_of_nodup hinv.1, hmap_len]
      have hmem_mk : Submodule.Quotient.mk (p := S) x ∈
          (classes.map (fun a ↦ Submodule.Quotient.mk (p := S) a.1)).toFinset := by
        rw [htoFinset]
        exact Finset.mem_univ _
      rw [List.mem_toFinset, List.mem_map] at hmem_mk
      obtain ⟨a, ha_cls, ha_eq⟩ := hmem_mk
      exact hmiss a ha_cls (by simp) ((Submodule.Quotient.eq S).mp ha_eq.symm)
    let v : X := π ⟨classes.length, hcard_lt⟩
    have hv_not_snd : v ∉ classes.map Prod.snd := by
      obtain ⟨_, _, hlen, hmap⟩ := hinv
      rw [hmap, List.mem_ofFn]
      rintro ⟨i, hi⟩
      have hval := congrArg Fin.val (π.injective hi)
      simp only [Fin.val_castLE] at hval
      omega
    have hcls'_nodup_q :
        ((classes ++ [(x, v)]).map (fun a ↦ Submodule.Quotient.mk (p := S) a.1)).Nodup := by
      rw [List.map_append, List.map_singleton, List.nodup_append]
      refine ⟨hinv.1, List.nodup_singleton _, ?_⟩
      intro q₁ hq₁ q₂ hq₂ heq
      rw [List.mem_singleton] at hq₂
      subst hq₂
      rw [List.mem_map] at hq₁
      obtain ⟨a, ha_cls, ha_q⟩ := hq₁
      have hmk : Submodule.Quotient.mk (p := S) x = Submodule.Quotient.mk a.1 :=
        (ha_q.trans heq).symm
      exact hmiss a ha_cls (by simp) ((Submodule.Quotient.eq S).mp hmk)
    have hcls'_len_p : (classes ++ [(x, v)]).length ≤ p ^ (n - Module.finrank (ZMod p) S) := by
      have hinj : Function.Injective (fun a : Fin (classes ++ [(x, v)]).length ↦
          Submodule.Quotient.mk (p := S) ((classes ++ [(x, v)])[a.1]).1) := by
        intro i j hij
        exact Fin.ext (nodup_getElem_eq_of_mkQ_eq hcls'_nodup_q i.isLt j.isLt hij)
      have hle := Fintype.card_le_of_injective _ hinj
      simpa [card_quotient_eq, Fintype.card_fin] using hle
    have hcls'_len_X : (classes ++ [(x, v)]).length ≤ Fintype.card X := by
      rw [List.length_append, List.length_singleton]
      exact hcard_lt
    have hcls'_map_v :
        (classes ++ [(x, v)]).map Prod.snd =
          List.ofFn fun i : Fin (classes ++ [(x, v)]).length ↦ π (Fin.castLE hcls'_len_X i) := by
      obtain ⟨_, _, hlen, hmap⟩ := hinv
      have hlen_eq : (classes ++ [(x, v)]).length = classes.length + 1 := by simp
      rw [List.map_append, List.map_singleton, hmap]
      refine List.ext_getElem ?_ ?_
      · simp [hlen_eq]
      · intro i hi1 hi2
        simp only [List.length_ofFn, List.getElem_append, List.getElem_ofFn,
          List.getElem_singleton]
        split_ifs with hil
        · rfl
        · have hi_eq : i = classes.length := by
            simp only [List.length_append, List.length_ofFn, List.length_singleton] at hi1
            omega
          simp [v, hi_eq]
    have hinv' : ClassesInv π S (classes ++ [(x, v)]) :=
      ⟨hcls'_nodup_q, hcls'_len_p, hcls'_len_X, hcls'_map_v⟩
    have hcls'_nodup_v := classesInv_snd_nodup hinv'
    have hcons : ∀ a ∈ classes ++ [(x, v)], ∀ b ∈ classes ++ [(x, v)],
        a.2 = b.2 ↔ a.1 - b.1 ∈ S := by
      intro a ha b hb
      constructor
      · intro hab
        obtain ⟨ia, hia, rfl⟩ := List.mem_iff_getElem.mp ha
        obtain ⟨ib, hib, rfl⟩ := List.mem_iff_getElem.mp hb
        have heq_idx : ia = ib := nodup_getElem_eq_of_snd_eq hcls'_nodup_v hia hib hab
        subst heq_idx
        simp
      · intro hsub_S
        obtain ⟨ia, hia, rfl⟩ := List.mem_iff_getElem.mp ha
        obtain ⟨ib, hib, rfl⟩ := List.mem_iff_getElem.mp hb
        have hqeq : Submodule.Quotient.mk (p := S) ((classes ++ [(x, v)])[ia]).1 =
            Submodule.Quotient.mk (p := S) ((classes ++ [(x, v)])[ib]).1 :=
          (Submodule.Quotient.eq S).mpr hsub_S
        have heq_idx : ia = ib := nodup_getElem_eq_of_mkQ_eq hcls'_nodup_q hia hib hqeq
        subst heq_idx
        rfl
    refine ⟨v, classes ++ [(x, v)], ?_, hinv', by simp, ?_, ?_, hcons, ?_⟩
    · rw [simulateQuery, dite_eq_left hcard_lt]
    · intro a ha; exact List.mem_append_left _ ha
    · exact ⟨(x, v), List.mem_append_right _ (by simp), by simp, rfl⟩
    · rw [simulateQuery, dite_eq_left hcard_lt]
      simp only [List.length_nil, zero_add]
      exact le_rfl
  | cons phead rest ih =>
    rcases phead with ⟨q, val⟩
    have hhead_cls : (q, val) ∈ classes := hsub _ (by simp)
    by_cases hxq : x - q ∈ S
    · refine ⟨val, classes, ?_, hinv, Nat.le_succ _, fun _ h ↦ h,
        ⟨(q, val), hhead_cls, hxq, rfl⟩, ?_, ?_⟩
      · rw [simulateQuery, QueryComplexity.DTree.eval_node, charFunc_eq_true_iff.mpr hxq]
        rfl
      · intro a ha b hb
        obtain ⟨ia, hia, rfl⟩ := List.mem_iff_getElem.mp ha
        obtain ⟨ib, hib, rfl⟩ := List.mem_iff_getElem.mp hb
        constructor
        · intro hab
          have heq_idx := nodup_getElem_eq_of_snd_eq hnodup_v hia hib hab
          subst heq_idx; simp
        · intro hsub_S
          have hqeq : Submodule.Quotient.mk (p := S) (classes[ia]).1 =
              Submodule.Quotient.mk (p := S) (classes[ib]).1 :=
            (Submodule.Quotient.eq S).mpr hsub_S
          have heq_idx := nodup_getElem_eq_of_mkQ_eq hinv.1 hia hib hqeq
          subst heq_idx; rfl
      · rw [simulateQuery, QueryComplexity.DTree.cost_node, charFunc_eq_true_iff.mpr hxq]
        simp only [↓reduceIte, List.length_cons]
        omega
    · have hsub' : ∀ a ∈ rest, a ∈ classes := fun a ha ↦ hsub a (List.mem_cons_of_mem _ ha)
      have hmiss' : ∀ a ∈ classes, a ∉ rest → x - a.1 ∉ S := by
        intro a ha ha_rest
        by_cases ha_head : a = (q, val)
        · subst ha_head; exact hxq
        · exact hmiss a ha (fun hc ↦ (List.mem_cons.mp hc).elim ha_head ha_rest)
      obtain ⟨ans, classes', heval, hinv', hlen, hpres, hwit, hcons, hcost⟩ := ih hsub' hmiss'
      refine ⟨ans, classes', ?_, hinv', hlen, hpres, hwit, hcons, ?_⟩
      · rw [simulateQuery, QueryComplexity.DTree.eval_node, charFunc_eq_false_iff.mpr hxq]
        exact heval
      · rw [simulateQuery, QueryComplexity.DTree.cost_node, charFunc_eq_false_iff.mpr hxq,
          List.length_cons]
        change 1 + (simulateQuery π classes x cont rest).cost (charFunc S) ≤
          rest.length + 1 + (cont ans classes').cost (charFunc S)
        omega

private lemma cost_step_arith (len c : ℕ) :
    len + ((len + 1) * c + c * (c - 1) / 2) =
      len * (1 + c) + ((1 + c) * ((1 + c) - 1) / 2) := by
  have hstep : (1 + c) * c / 2 = c + c * (c - 1) / 2 := by
    cases c with
    | zero => simp
    | succ c' =>
      have hmul : (1 + (c' + 1)) * (c' + 1) = 2 * (c' + 1) + (c' + 1) * c' := by ring
      rw [Nat.add_sub_cancel, hmul, Nat.mul_add_div (by decide)]
  have hsub1 : (1 + c) - 1 = c := Nat.add_sub_cancel_left 1 c
  rw [hsub1, hstep]
  ring

private theorem compileTreeToChar_spec {X : Type*} [Fintype X]
    (π : Fin (Fintype.card X) ≃ X) (hX : p ^ (n - k) ≤ Fintype.card X)
    (T : QueryComplexity.DTree (Fin n → ZMod p) X (Submodule (ZMod p) (Fin n → ZMod p)))
    {S : Submodule (ZMod p) (Fin n → ZMod p)} (hS : Module.finrank (ZMod p) S = k)
    (classes : List ((Fin n → ZMod p) × X)) (hinv : ClassesInv π S classes)
    (hcons : ∀ a ∈ classes, ∀ b ∈ classes, a.2 = b.2 ↔ a.1 - b.1 ∈ S) :
    ∃ (classes_out : List ((Fin n → ZMod p) × X)),
      ClassesInv π S classes_out ∧
      (∀ a ∈ classes, a ∈ classes_out) ∧
      (∀ a ∈ classes_out, ∀ b ∈ classes_out, a.2 = b.2 ↔ a.1 - b.1 ∈ S) ∧
      (∃ f : (Fin n → ZMod p) → X,
        IsGSPFunction p n k S f ∧
        (∀ a ∈ classes_out, f a.1 = a.2) ∧
        (compileTreeToChar π T classes).eval (charFunc S) = T.eval f ∧
        (compileTreeToChar π T classes).cost (charFunc S) ≤
          classes.length * T.cost f + T.cost f * (T.cost f - 1) / 2) ∧
      (∀ f : (Fin n → ZMod p) → X, IsGSPFunction p n k S f →
        (∀ a ∈ classes_out, f a.1 = a.2) →
        (compileTreeToChar π T classes).eval (charFunc S) = T.eval f ∧
        (compileTreeToChar π T classes).cost (charFunc S) ≤
          classes.length * T.cost f + T.cost f * (T.cost f - 1) / 2) := by
  classical
  have _ : Nonempty X := ⟨π ⟨0, lt_of_lt_of_le (pow_pos (Fact.out : p.Prime).pos _) hX⟩⟩
  induction T generalizing classes with
  | leaf out =>
    let Q : Finset (Fin n → ZMod p) := (classes.map Prod.fst).toFinset
    let g : (Fin n → ZMod p) → X := fun x ↦
      if h : ∃ a ∈ classes, a.1 = x then h.choose.2 else Classical.arbitrary X
    have hg_mem : ∀ a ∈ classes, g a.1 = a.2 := by
      intro a ha
      have hex : ∃ b ∈ classes, b.1 = a.1 := ⟨a, ha, rfl⟩
      dsimp only [g]
      rw [dite_eq_left hex]
      have hb := hex.choose_spec
      obtain ⟨ia, hia, rfl⟩ := List.mem_iff_getElem.mp ha
      obtain ⟨ib, hib, hbeq⟩ := List.mem_iff_getElem.mp hb.1
      have hqeq : Submodule.Quotient.mk (p := S) (classes[ib]).1 =
          Submodule.Quotient.mk (p := S) (classes[ia]).1 := by
        have h1 : (classes[ib]).1 = (classes[ia]).1 := hbeq.symm ▸ hb.2
        rw [h1]
      have hidx := nodup_getElem_eq_of_mkQ_eq hinv.1 hib hia hqeq
      subst hidx
      exact congrArg Prod.snd hbeq.symm
    have hg_cons : ∀ x ∈ Q, ∀ y ∈ Q, g x = g y ↔ x - y ∈ S := by
      intro x hx y hy
      rw [List.mem_toFinset, List.mem_map] at hx hy
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      rw [hg_mem a ha, hg_mem b hb]
      exact hcons a ha b hb
    obtain ⟨f, hf, hfg⟩ := exists_isGSPFunction_of_eq_on hX hS Q g hg_cons
    refine ⟨classes, hinv, fun _ h ↦ h, hcons, ⟨f, hf, ?_, ?_, ?_⟩, ?_⟩
    · intro a ha
      rw [hfg a.1 (List.mem_toFinset.mpr (List.mem_map_of_mem ha)), hg_mem a ha]
    · rw [compileTreeToChar_leaf, QueryComplexity.DTree.eval_leaf, QueryComplexity.DTree.eval_leaf]
    · rw [compileTreeToChar_leaf, QueryComplexity.DTree.cost_leaf]; exact Nat.zero_le _
    · intro f' _ _
      refine ⟨?_, ?_⟩
      · rw [compileTreeToChar_leaf, QueryComplexity.DTree.eval_leaf,
          QueryComplexity.DTree.eval_leaf]
      · rw [compileTreeToChar_leaf, QueryComplexity.DTree.cost_leaf]; exact Nat.zero_le _
  | node x next ih =>
    have hmiss_nil : ∀ a ∈ classes, a ∉ classes → x - a.1 ∉ S := fun _ ha hc ↦ absurd ha hc
    obtain ⟨ans, classes', heval_sim, hinv', hlen, hpres, ⟨a₀, ha₀, hx_sub, ha₀_val⟩, hcons',
      hcost_sim⟩ :=
      simulateQuery_eval_and_classes π hX hS classes hinv x classes (fun _ h ↦ h)
        hmiss_nil (fun ans' cl' ↦ compileTreeToChar π (next ans') cl')
    obtain ⟨classes_out, hinv_out, hpres_out, hcons_out, ⟨f, hf, hf_cls', heval_rec, hcost_rec⟩,
      hall⟩ := ih ans classes' hinv' hcons'
    have hfx_any : ∀ g : (Fin n → ZMod p) → X, IsGSPFunction p n k S g →
        (∀ a ∈ classes_out, g a.1 = a.2) → g x = ans := by
      intro g hg hg_cls
      have hga₀ : g a₀.1 = a₀.2 := hg_cls a₀ (hpres_out a₀ ha₀)
      have hgeq : g x = g a₀.1 := (hg.eq_iff x a₀.1).mpr hx_sub
      rw [hgeq, hga₀, ha₀_val]
    have hfx : f x = ans := hfx_any f hf hf_cls'
    refine ⟨classes_out, hinv_out, fun a ha ↦ hpres_out a (hpres a ha), hcons_out,
      ⟨f, hf, hf_cls', ?_, ?_⟩, ?_⟩
    · rw [compileTreeToChar_node, heval_sim, QueryComplexity.DTree.eval_node, hfx, heval_rec]
    · rw [compileTreeToChar_node]
      have hcost_node : QueryComplexity.DTree.cost (.node x next) f = 1 + (next (f x)).cost f := rfl
      rw [hcost_node, hfx]
      set c := (next ans).cost f
      have hcost_rec' : (compileTreeToChar π (next ans) classes').cost (charFunc S) ≤
          (classes.length + 1) * c + c * (c - 1) / 2 :=
        hcost_rec.trans (Nat.add_le_add_right (Nat.mul_le_mul_right c hlen) _)
      have htot := hcost_sim.trans (Nat.add_le_add_left hcost_rec' classes.length)
      rw [cost_step_arith classes.length c] at htot
      exact htot
    · intro g hg hg_cls
      have hgx : g x = ans := hfx_any g hg hg_cls
      obtain ⟨heval_g, hcost_g⟩ := hall g hg (fun a ha ↦ hg_cls a ha)
      refine ⟨?_, ?_⟩
      · rw [compileTreeToChar_node, heval_sim, QueryComplexity.DTree.eval_node, hgx, heval_g]
      · rw [compileTreeToChar_node]
        have hcost_node :
            QueryComplexity.DTree.cost (.node x next) g = 1 + (next (g x)).cost g := rfl
        rw [hcost_node, hgx]
        set c := (next ans).cost g
        have hcost_g' : (compileTreeToChar π (next ans) classes').cost (charFunc S) ≤
            (classes.length + 1) * c + c * (c - 1) / 2 :=
          hcost_g.trans (Nat.add_le_add_right (Nat.mul_le_mul_right c hlen) _)
        have htot := hcost_sim.trans (Nat.add_le_add_left hcost_g' classes.length)
        rw [cost_step_arith classes.length c] at htot
        exact htot

private lemma natCast_descFactorial_mul_factorial {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    Nat.factorial (c - b) * Nat.descFactorial (c - a) (b - a) = Nat.factorial (c - a) := by
  have h1 := Nat.descFactorial_mul_descFactorial (k := b - a) (m := c - a) (n := c - a) (by omega)
  have hsub : c - a - (b - a) = c - b := by omega
  rw [hsub, Nat.descFactorial_self, Nat.descFactorial_self] at h1
  exact h1

omit [Fact p.Prime] in
private def permPrefixToFun {X : Type*} [Fintype X] [DecidableEq X]
    (vals : List X) (hlen : vals.length ≤ Fintype.card X)
    (q : {π : Fin (Fintype.card X) ≃ X //
      ∀ (i : ℕ) (hi : i < vals.length), π ⟨i, lt_of_lt_of_le hi hlen⟩ = vals[i]}) :
    {j : Fin (Fintype.card X) // vals.length ≤ j.1} ≃ {v : X // v ∉ vals.toFinset} where
  toFun j := ⟨q.1 j.1, by
    intro hv
    rw [List.mem_toFinset, List.mem_iff_getElem] at hv
    obtain ⟨i, hi, hval⟩ := hv
    have heq := q.1.injective ((q.2 i hi).trans hval)
    have hval_j := congrArg Fin.val heq
    have hj2 := j.2
    dsimp only at hval_j
    omega⟩
  invFun v := ⟨q.1.symm v.1, by
    by_contra! hlt
    have heq := q.2 (q.1.symm v.1).1 hlt
    have hv_eq : v.1 = vals[(q.1.symm v.1).1] := by
      calc v.1 = q.1 (q.1.symm v.1) := (q.1.apply_symm_apply v.1).symm
        _ = q.1 ⟨(q.1.symm v.1).1, lt_of_lt_of_le hlt hlen⟩ := rfl
        _ = vals[(q.1.symm v.1).1] := heq
    exact v.2 (List.mem_toFinset.mpr (hv_eq ▸ List.getElem_mem hlt))⟩
  left_inv j := Subtype.ext (q.1.symm_apply_apply j.1)
  right_inv v := Subtype.ext (q.1.apply_symm_apply v.1)

omit [Fact p.Prime] in
private def permPrefixInvFun {X : Type*} [Fintype X] [DecidableEq X]
    (vals : List X) (hnodup : vals.Nodup) (hlen : vals.length ≤ Fintype.card X)
    (τ : {j : Fin (Fintype.card X) // vals.length ≤ j.1} ≃ {v : X // v ∉ vals.toFinset}) :
    {π : Fin (Fintype.card X) ≃ X //
      ∀ (i : ℕ) (hi : i < vals.length), π ⟨i, lt_of_lt_of_le hi hlen⟩ = vals[i]} :=
  ⟨{ toFun := fun j ↦
      if hj : j.1 < vals.length then vals[j.1] else (τ ⟨j, Nat.not_lt.mp hj⟩).1
     invFun := fun x ↦
      if hx : x ∈ vals then
        ⟨vals.idxOf x, lt_of_lt_of_le (List.idxOf_lt_length_iff.mpr hx) hlen⟩
      else
        (τ.symm ⟨x, List.mem_toFinset.not.mpr hx⟩).1
     left_inv := fun j ↦ by
      dsimp only
      by_cases hj : j.1 < vals.length
      · rw [dite_eq_left hj, dite_eq_left (List.getElem_mem hj)]
        exact Fin.ext (List.Nodup.idxOf_getElem hnodup j.1 hj)
      · rw [dite_eq_right hj]
        have hnot : (τ ⟨j, Nat.not_lt.mp hj⟩).1 ∉ vals :=
          List.mem_toFinset.not.mp (τ ⟨j, Nat.not_lt.mp hj⟩).2
        rw [dite_eq_right hnot]
        exact congrArg Subtype.val (τ.symm_apply_apply ⟨j, Nat.not_lt.mp hj⟩)
     right_inv := fun x ↦ by
      dsimp only
      by_cases hx : x ∈ vals
      · rw [dite_eq_left hx, dite_eq_left (List.idxOf_lt_length_iff.mpr hx)]
        exact List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hx)
      · rw [dite_eq_right hx]
        have hj : ¬ (τ.symm ⟨x, List.mem_toFinset.not.mpr hx⟩).1.1 < vals.length :=
          Nat.not_lt.mpr (τ.symm ⟨x, List.mem_toFinset.not.mpr hx⟩).2
        rw [dite_eq_right hj]
        exact congrArg Subtype.val (τ.apply_symm_apply ⟨x, List.mem_toFinset.not.mpr hx⟩) },
   fun i hi ↦ dite_eq_left hi⟩

omit [Fact p.Prime] in
private lemma permPrefix_left_inv {X : Type*} [Fintype X] [DecidableEq X]
    (vals : List X) (hnodup : vals.Nodup) (hlen : vals.length ≤ Fintype.card X)
    (q : {π : Fin (Fintype.card X) ≃ X //
      ∀ (i : ℕ) (hi : i < vals.length), π ⟨i, lt_of_lt_of_le hi hlen⟩ = vals[i]}) :
    permPrefixInvFun vals hnodup hlen (permPrefixToFun vals hlen q) = q := by
  apply Subtype.ext
  ext j
  change (if hj : j.1 < vals.length then vals[j.1] else q.1 j) = q.1 j
  by_cases hj : j.1 < vals.length
  · rw [dite_eq_left hj]
    exact (q.2 j.1 hj).symm
  · rw [dite_eq_right hj]

omit [Fact p.Prime] in
private lemma permPrefix_right_inv {X : Type*} [Fintype X] [DecidableEq X]
    (vals : List X) (hnodup : vals.Nodup) (hlen : vals.length ≤ Fintype.card X)
    (τ : {j : Fin (Fintype.card X) // vals.length ≤ j.1} ≃ {v : X // v ∉ vals.toFinset}) :
    permPrefixToFun vals hlen (permPrefixInvFun vals hnodup hlen τ) = τ := by
  ext j
  change (if hj : j.1.1 < vals.length then vals[j.1.1] else (τ j).1) = (τ j).1
  rw [dite_eq_right (Nat.not_lt.mpr j.2)]

omit [Fact p.Prime] in
private lemma card_permPrefix {X : Type*} [Fintype X]
    (vals : List X) (hnodup : vals.Nodup) (hlen : vals.length ≤ Fintype.card X) :
    Nat.card {π : Fin (Fintype.card X) ≃ X //
        ∀ (i : ℕ) (hi : i < vals.length), π ⟨i, lt_of_lt_of_le hi hlen⟩ = vals[i]} =
      Nat.factorial (Fintype.card X - vals.length) := by
  classical
  let s : Finset X := vals.toFinset
  have hscard : s.card = vals.length := List.toFinset_card_of_nodup hnodup
  let e : {π : Fin (Fintype.card X) ≃ X //
        ∀ (i : ℕ) (hi : i < vals.length), π ⟨i, lt_of_lt_of_le hi hlen⟩ = vals[i]} ≃
      ({j : Fin (Fintype.card X) // vals.length ≤ j.1} ≃ {v : X // v ∉ s}) :=
    { toFun := permPrefixToFun vals hlen
      invFun := permPrefixInvFun vals hnodup hlen
      left_inv := permPrefix_left_inv vals hnodup hlen
      right_inv := permPrefix_right_inv vals hnodup hlen }
  have hcard_dom : Fintype.card {j : Fin (Fintype.card X) // vals.length ≤ j.1} =
      Fintype.card X - vals.length := by
    let e2 : {j : Fin (Fintype.card X) // vals.length ≤ j.1} ≃ Fin (Fintype.card X - vals.length) :=
      { toFun := fun j ↦ ⟨j.1.1 - vals.length, by omega⟩
        invFun := fun k ↦ ⟨⟨k.1 + vals.length, by omega⟩, Nat.le_add_left _ _⟩
        left_inv := fun j ↦ Subtype.ext (Fin.ext (Nat.sub_add_cancel j.2))
        right_inv := fun k ↦ Fin.ext (Nat.add_sub_cancel k.1 vals.length) }
    rw [Fintype.card_congr e2, Fintype.card_fin]
  have hcard_cod : Fintype.card {v : X // v ∉ s} = Fintype.card X - vals.length := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hscard]
  have heq_sub : {j : Fin (Fintype.card X) // vals.length ≤ j.1} ≃ {v : X // v ∉ s} :=
    Fintype.equivOfCardEq (hcard_dom.trans hcard_cod.symm)
  let e_perm : ({j : Fin (Fintype.card X) // vals.length ≤ j.1} ≃ {v : X // v ∉ s}) ≃
      Equiv.Perm {v : X // v ∉ s} :=
    Equiv.equivCongr heq_sub (Equiv.refl _)
  rw [Nat.card_congr (e.trans e_perm), Nat.card_eq_fintype_card, Fintype.card_perm, hcard_cod]

private lemma simulateQuery_zip_eval {X : Type*} [Fintype X]
    {S : Submodule (ZMod p) (Fin n → ZMod p)} (π : Fin (Fintype.card X) ≃ X)
    (qs : List (Fin n → ZMod p)) (vals : List X) (hlen_q : qs.length = vals.length)
    (pending : List ((Fin n → ZMod p) × X)) (hp : pending <:+ qs.zip vals)
    (x : Fin n → ZMod p)
    (hmiss : ∀ qv ∈ qs.zip vals, qv ∉ pending → x - qv.1 ∉ S)
    (cont : X → List ((Fin n → ZMod p) × X) →
      QueryComplexity.DTree (Fin n → ZMod p) Bool (Submodule (ZMod p) (Fin n → ZMod p))) :
    (∃ (i : ℕ) (hi : i < qs.length),
      x - qs[i] ∈ S ∧
      (simulateQuery π (qs.zip vals) x cont pending).eval (charFunc S) =
        (cont (vals[i]'(hlen_q ▸ hi)) (qs.zip vals)).eval (charFunc S)) ∨
    ((∀ (i : ℕ) (hi : i < qs.length), x - qs[i] ∉ S) ∧
      (simulateQuery π (qs.zip vals) x cont pending).eval (charFunc S) =
        if h : (qs.zip vals).length < Fintype.card X then
          (cont (π ⟨(qs.zip vals).length, h⟩)
            ((qs.zip vals) ++ [(x, π ⟨(qs.zip vals).length, h⟩)])).eval (charFunc S)
        else (QueryComplexity.DTree.leaf (⊥ : Submodule (ZMod p) (Fin n → ZMod p))).eval
          (charFunc S)) := by
  induction pending with
  | nil =>
    right
    refine ⟨?_, ?_⟩
    · intro i hi
      have hi_v : i < vals.length := hlen_q ▸ hi
      have hmem : (qs[i], vals[i]'hi_v) ∈ qs.zip vals := by
        rw [List.mem_iff_getElem]
        refine ⟨i, by rw [List.length_zip, hlen_q, min_self]; exact hi_v, ?_⟩
        rw [List.getElem_zip]
      exact hmiss _ hmem (by simp)
    · rw [simulateQuery]
      split_ifs with h <;> rfl
  | cons phead rest ih =>
    rcases phead with ⟨q, val⟩
    have hhead_mem : (q, val) ∈ qs.zip vals := hp.subset (by simp)
    have hrest_suf : rest <:+ qs.zip vals := List.IsSuffix.trans (List.suffix_cons _ _) hp
    by_cases hxq : x - q ∈ S
    · left
      rw [List.mem_iff_getElem] at hhead_mem
      obtain ⟨i, hi, hget⟩ := hhead_mem
      have hi_q : i < qs.length := by
        rw [List.length_zip, hlen_q, min_self] at hi
        exact hlen_q ▸ hi
      rw [List.getElem_zip] at hget
      have hq_eq : qs[i] = q := congrArg Prod.fst hget
      have hv_eq : vals[i]'(hlen_q ▸ hi_q) = val := congrArg Prod.snd hget
      refine ⟨i, hi_q, hq_eq.symm ▸ hxq, ?_⟩
      rw [simulateQuery, QueryComplexity.DTree.eval_node, charFunc_eq_true_iff.mpr hxq]
      change (cont val (qs.zip vals)).eval (charFunc S) =
        (cont vals[i] (qs.zip vals)).eval (charFunc S)
      rw [hv_eq]
    · have hmiss' : ∀ qv ∈ qs.zip vals, qv ∉ rest → x - qv.1 ∉ S := by
        intro qv hqv hnot
        by_cases heq : qv = (q, val)
        · subst heq; exact hxq
        · exact hmiss qv hqv (fun hc ↦ (List.mem_cons.mp hc).elim heq hnot)
      have heval_step :
          (simulateQuery π (qs.zip vals) x cont ((q, val) :: rest)).eval (charFunc S) =
            (simulateQuery π (qs.zip vals) x cont rest).eval (charFunc S) := by
        rw [simulateQuery, QueryComplexity.DTree.eval_node, charFunc_eq_false_iff.mpr hxq]
        rfl
      rcases ih hrest_suf hmiss' with ⟨i, hi, hmem_i, hrec⟩ | ⟨hall_miss, hrec⟩
      · exact Or.inl ⟨i, hi, hmem_i, heval_step.trans hrec⟩
      · exact Or.inr ⟨hall_miss, heval_step.trans hrec⟩

private lemma card_sigmaPrefix {X : Type*} [Fintype X] [DecidableEq X]
    (hX_pos : 0 < Fintype.card X)
    {S : Submodule (ZMod p) (Fin n → ZMod p)} (hS : Module.finrank (ZMod p) S = k)
    (qs : List (Fin n → ZMod p)) (vals : List X) (hlen : qs.length = vals.length)
    (hnodup_q : (qs.map (Submodule.Quotient.mk (p := S))).Nodup)
    (hnodup_v : vals.Nodup) :
    (Finset.univ.filter fun σ : ((Fin n → ZMod p) ⧸ S) ↪ X ↦
      ∀ (i : ℕ) (hi : i < qs.length),
        σ (Submodule.Quotient.mk qs[i]) = vals[i]'(hlen ▸ hi)).card =
      Nat.descFactorial (Fintype.card X - vals.length) (p ^ (n - k) - vals.length) := by
  classical
  obtain ⟨x_arb⟩ := Fintype.card_pos_iff.mp hX_pos
  let Q : Finset (Fin n → ZMod p) := qs.toFinset
  let g : (Fin n → ZMod p) → X := fun x ↦
    if h : ∃ i : Fin qs.length, Submodule.Quotient.mk (p := S) x = Submodule.Quotient.mk qs[i.1]
    then vals[h.choose.1]'(lt_of_lt_of_eq h.choose.2 hlen)
    else x_arb
  have hnodup_mkq_get : ∀ {a b : ℕ} (ha : a < qs.length) (hb : b < qs.length),
      Submodule.Quotient.mk (p := S) qs[a] = Submodule.Quotient.mk (p := S) qs[b] → a = b := by
    intro a b ha hb hq
    have hinj := List.nodup_iff_injective_getElem.mp hnodup_q
    have hlt1 : a < (qs.map (Submodule.Quotient.mk (p := S))).length := by simpa using ha
    have hlt2 : b < (qs.map (Submodule.Quotient.mk (p := S))).length := by simpa using hb
    have hget :
        (qs.map (Submodule.Quotient.mk (p := S)))[a] =
          (qs.map (Submodule.Quotient.mk (p := S)))[b] := by simpa using hq
    exact congrArg Fin.val (hinj (a₁ := ⟨a, hlt1⟩) (a₂ := ⟨b, hlt2⟩) hget)
  have hnodup_vals_get : ∀ {a b : ℕ} (ha : a < vals.length) (hb : b < vals.length),
      vals[a] = vals[b] → a = b := by
    intro a b ha hb hv
    have hinj := List.nodup_iff_injective_getElem.mp hnodup_v
    exact congrArg Fin.val (hinj (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) hv)
  have hg_idx : ∀ (i : ℕ) (hi : i < qs.length), g qs[i] = vals[i]'(hlen ▸ hi) := by
    intro i hi
    have hex : ∃ j : Fin qs.length,
        Submodule.Quotient.mk (p := S) qs[i] = Submodule.Quotient.mk qs[j.1] :=
      ⟨⟨i, hi⟩, rfl⟩
    dsimp only [g]
    rw [dite_eq_left hex]
    have hq : Submodule.Quotient.mk (p := S) qs[i] =
        Submodule.Quotient.mk (p := S) qs[hex.choose.1] := hex.choose_spec
    have hidx : hex.choose.1 = i := (hnodup_mkq_get hi hex.choose.2 hq).symm
    have hfin : (⟨hex.choose.1, lt_of_lt_of_eq hex.choose.2 hlen⟩ : Fin vals.length) =
        ⟨i, hlen ▸ hi⟩ := Fin.ext hidx
    exact congrArg (fun j : Fin vals.length ↦ vals[j.1]'j.2) hfin
  have hcons : ∀ x ∈ Q, ∀ y ∈ Q, g x = g y ↔ x - y ∈ S := by
    intro x hx y hy
    rw [List.mem_toFinset, List.mem_iff_getElem] at hx hy
    obtain ⟨ix, hix, rfl⟩ := hx
    obtain ⟨iy, hiy, rfl⟩ := hy
    rw [hg_idx ix hix, hg_idx iy hiy]
    constructor
    · intro heq
      have hidx := hnodup_vals_get (hlen ▸ hix) (hlen ▸ hiy) heq
      subst hidx
      rw [sub_self]
      exact S.zero_mem
    · intro hsub
      have hq : Submodule.Quotient.mk (p := S) qs[ix] = Submodule.Quotient.mk (p := S) qs[iy] :=
        (Submodule.Quotient.eq S).mpr hsub
      have hidx := hnodup_mkq_get hix hiy hq
      subst hidx
      rfl
  have hcard_img : (Q.image g).card = vals.length := by
    rw [← Finset.card_range vals.length]
    refine Finset.card_bij (fun y _ ↦ vals.idxOf y) ?_ ?_ ?_
    · intro y hy
      rw [Finset.mem_image] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      rw [List.mem_toFinset, List.mem_iff_getElem] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      rw [hg_idx i hi, List.Nodup.idxOf_getElem hnodup_v i (hlen ▸ hi), Finset.mem_range]
      exact hlen ▸ hi
    · intro y₁ hy₁ y₂ hy₂ heq
      rw [Finset.mem_image] at hy₁ hy₂
      obtain ⟨x₁, hx₁, rfl⟩ := hy₁
      obtain ⟨x₂, hx₂, rfl⟩ := hy₂
      rw [List.mem_toFinset, List.mem_iff_getElem] at hx₁ hx₂
      obtain ⟨i₁, hi₁, rfl⟩ := hx₁
      obtain ⟨i₂, hi₂, rfl⟩ := hx₂
      rw [hg_idx i₁ hi₁, hg_idx i₂ hi₂] at heq ⊢
      rw [List.Nodup.idxOf_getElem hnodup_v i₁ (hlen ▸ hi₁),
        List.Nodup.idxOf_getElem hnodup_v i₂ (hlen ▸ hi₂)] at heq
      subst heq
      rfl
    · intro i hi
      rw [Finset.mem_range] at hi
      have hiq : i < qs.length := hlen ▸ hi
      refine ⟨vals[i], Finset.mem_image.mpr ⟨qs[i], List.mem_toFinset.mpr (List.getElem_mem hiq),
        hg_idx i hiq⟩, ?_⟩
      exact List.Nodup.idxOf_getElem hnodup_v i hi
  have heq_sub :
      (Finset.univ.filter fun σ : ((Fin n → ZMod p) ⧸ S) ↪ X ↦
        ∀ (i : ℕ) (hi : i < qs.length),
          σ (Submodule.Quotient.mk qs[i]) = vals[i]'(hlen ▸ hi)) =
      Finset.univ.filter fun σ : ((Fin n → ZMod p) ⧸ S) ↪ X ↦
        ∀ x ∈ Q, σ (Submodule.Quotient.mk x) = g x := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h x hx
      rw [List.mem_toFinset, List.mem_iff_getElem] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      rw [hg_idx i hi]
      exact h i hi
    · intro h i hi
      rw [← hg_idx i hi]
      exact h qs[i] (List.mem_toFinset.mpr (List.getElem_mem hi))
  rw [heq_sub, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    card_quotient_embedding_agree_on hS Q g hcons, hcard_img]

private theorem compileTreeToChar_error_avg {X : Type*} [Fintype X] [DecidableEq X]
    (hX : p ^ (n - k) ≤ Fintype.card X)
    {S : Submodule (ZMod p) (Fin n → ZMod p)} (hS : Module.finrank (ZMod p) S = k)
    (T : QueryComplexity.DTree (Fin n → ZMod p) X (Submodule (ZMod p) (Fin n → ZMod p)))
    (qs : List (Fin n → ZMod p)) (vals : List X) (hlen : qs.length = vals.length)
    (hnodup_q : (qs.map (Submodule.Quotient.mk (p := S))).Nodup)
    (hnodup_v : vals.Nodup) (hle_q : qs.length ≤ p ^ (n - k)) :
    Nat.factorial (Fintype.card X - p ^ (n - k)) *
        ((Finset.univ.filter fun σ : ((Fin n → ZMod p) ⧸ S) ↪ X ↦
          (∀ (i : ℕ) (hi : i < qs.length),
            σ (Submodule.Quotient.mk qs[i]) = vals[i]'(hlen ▸ hi)) ∧
          T.eval (fun x ↦ σ (Submodule.Quotient.mk x)) ≠ S).card) =
      (Finset.univ.filter fun π : Fin (Fintype.card X) ≃ X ↦
        (∀ (i : ℕ) (hi : i < vals.length),
          π ⟨i, lt_of_lt_of_le hi (hlen ▸ hle_q.trans hX)⟩ = vals[i]) ∧
        (compileTreeToChar π T (qs.zip vals)).eval (charFunc S) ≠ S).card := by
  have hX_pos : 0 < Fintype.card X := lt_of_lt_of_le (pow_pos (Fact.out : p.Prime).pos _) hX
  induction T generalizing qs vals with
  | leaf out =>
    have heval_sig : ∀ σ : ((Fin n → ZMod p) ⧸ S) ↪ X,
        (QueryComplexity.DTree.leaf out).eval (fun x ↦ σ (Submodule.Quotient.mk x)) = out :=
      fun _ ↦ rfl
    have heval_pi : ∀ π : Fin (Fintype.card X) ≃ X,
        (compileTreeToChar π (.leaf out) (qs.zip vals)).eval (charFunc S) = out :=
      fun _ ↦ rfl
    simp_rw [heval_sig, heval_pi]
    by_cases hout : out = S
    · simp [hout]
    · simp only [ne_eq, hout, not_false_eq_true, and_true]
      have hcard_rhs :
          (Finset.univ.filter fun π : Fin (Fintype.card X) ≃ X ↦
              ∀ (i : ℕ) (hi : i < vals.length),
                π ⟨i, lt_of_lt_of_le hi (hlen ▸ hle_q.trans hX)⟩ = vals[i]).card =
            Nat.factorial (Fintype.card X - vals.length) := by
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card (α :=
          {π : Fin (Fintype.card X) ≃ X //
            ∀ (i : ℕ) (hi : i < vals.length),
              π ⟨i, lt_of_lt_of_le hi (hlen ▸ hle_q.trans hX)⟩ = vals[i]})]
        exact card_permPrefix vals hnodup_v (hlen ▸ hle_q.trans hX)
      rw [card_sigmaPrefix hX_pos hS qs vals hlen hnodup_q hnodup_v, hcard_rhs]
      have hlen_le : vals.length ≤ p ^ (n - k) := hlen ▸ hle_q
      exact natCast_descFactorial_mul_factorial hlen_le hX
  | node x next ih =>
    by_cases hex : ∃ (i : ℕ) (hi : i < qs.length), x - qs[i] ∈ S
    · obtain ⟨i₀, hi₀, hx_mem⟩ := hex
      set v₀ : X := vals[i₀]'(hlen ▸ hi₀)
      have hsig_eq :
          (Finset.univ.filter fun σ : ((Fin n → ZMod p) ⧸ S) ↪ X ↦
            (∀ (i : ℕ) (hi : i < qs.length),
              σ (Submodule.Quotient.mk qs[i]) = vals[i]'(hlen ▸ hi)) ∧
            (QueryComplexity.DTree.node x next).eval (fun y ↦ σ (Submodule.Quotient.mk y)) ≠ S) =
          Finset.univ.filter fun σ : ((Fin n → ZMod p) ⧸ S) ↪ X ↦
            (∀ (i : ℕ) (hi : i < qs.length),
              σ (Submodule.Quotient.mk qs[i]) = vals[i]'(hlen ▸ hi)) ∧
            (next v₀).eval (fun y ↦ σ (Submodule.Quotient.mk y)) ≠ S := by
        ext σ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [QueryComplexity.DTree.eval_node]
        constructor
        · intro hpair
          have hσ := hpair.1
          have hne := hpair.2
          have hqx : Submodule.Quotient.mk (p := S) x = Submodule.Quotient.mk qs[i₀] :=
            (Submodule.Quotient.eq S).mpr hx_mem
          rw [hqx, hσ i₀ hi₀] at hne
          exact ⟨hσ, hne⟩
        · intro hpair
          have hσ := hpair.1
          have hne := hpair.2
          have hqx : Submodule.Quotient.mk (p := S) x = Submodule.Quotient.mk qs[i₀] :=
            (Submodule.Quotient.eq S).mpr hx_mem
          refine ⟨hσ, ?_⟩
          rwa [hqx, hσ i₀ hi₀]
      have hpi_eq :
          (Finset.univ.filter fun π : Fin (Fintype.card X) ≃ X ↦
            (∀ (i : ℕ) (hi : i < vals.length),
              π ⟨i, lt_of_lt_of_le hi (hlen ▸ hle_q.trans hX)⟩ = vals[i]) ∧
            (compileTreeToChar π (.node x next) (qs.zip vals)).eval (charFunc S) ≠ S) =
          Finset.univ.filter fun π : Fin (Fintype.card X) ≃ X ↦
            (∀ (i : ℕ) (hi : i < vals.length),
              π ⟨i, lt_of_lt_of_le hi (hlen ▸ hle_q.trans hX)⟩ = vals[i]) ∧
            (compileTreeToChar π (next v₀) (qs.zip vals)).eval (charFunc S) ≠ S := by
        ext π
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hmiss_nil : ∀ qv ∈ qs.zip vals, qv ∉ qs.zip vals → x - qv.1 ∉ S :=
          fun _ h hc ↦ absurd h hc
        have hsim_eq :
            (compileTreeToChar π (.node x next) (qs.zip vals)).eval (charFunc S) =
              (compileTreeToChar π (next v₀) (qs.zip vals)).eval (charFunc S) := by
          rw [compileTreeToChar_node]
          rcases simulateQuery_zip_eval π qs vals hlen (qs.zip vals) List.suffix_rfl x
              hmiss_nil (fun ans cl ↦ compileTreeToChar π (next ans) cl) with
            ⟨i₁, hi₁, hmem₁, hev⟩ | ⟨hall, _⟩
          · have hqeq : Submodule.Quotient.mk (p := S) qs[i₁] = Submodule.Quotient.mk qs[i₀] :=
              (Submodule.Quotient.eq S).mpr (by
                have hsub := S.sub_mem hx_mem hmem₁
                have hrew : (x - qs[i₀]) - (x - qs[i₁]) = qs[i₁] - qs[i₀] := by abel
                rwa [hrew] at hsub)
            have hinj := List.nodup_iff_injective_getElem.mp hnodup_q
            have hlt1 : i₁ < (qs.map (Submodule.Quotient.mk (p := S))).length := by simpa using hi₁
            have hlt2 : i₀ < (qs.map (Submodule.Quotient.mk (p := S))).length := by simpa using hi₀
            have hget :
                (qs.map (Submodule.Quotient.mk (p := S)))[i₁] =
                  (qs.map (Submodule.Quotient.mk (p := S)))[i₀] := by simpa using hqeq
            have hidx := congrArg Fin.val (hinj (a₁ := ⟨i₁, hlt1⟩) (a₂ := ⟨i₀, hlt2⟩) hget)
            subst hidx
            exact hev
          · exact False.elim (hall i₀ hi₀ hx_mem)
        rw [hsim_eq]
      rw [hsig_eq, hpi_eq]
      exact ih v₀ qs vals hlen hnodup_q hnodup_v hle_q
    · push Not at hex
      have hnodup_q' : ((qs ++ [x]).map (Submodule.Quotient.mk (p := S))).Nodup := by
        rw [List.map_append, List.map_singleton, List.nodup_append]
        refine ⟨hnodup_q, List.nodup_singleton _, ?_⟩
        intro q₁ hq₁ q₂ hq₂ heq
        rw [List.mem_singleton] at hq₂
        subst hq₂
        rw [List.mem_map] at hq₁
        obtain ⟨a, ha_mem, ha⟩ := hq₁
        rw [List.mem_iff_getElem] at ha_mem
        obtain ⟨i, hi, rfl⟩ := ha_mem
        exact hex i hi ((Submodule.Quotient.eq S).mp (heq.symm.trans ha.symm))
      have hle_q' : (qs ++ [x]).length ≤ p ^ (n - k) := by
        have hinj : Function.Injective fun i : Fin (qs ++ [x]).length ↦
            Submodule.Quotient.mk (p := S) ((qs ++ [x])[i.1]) := by
          intro i j hij
          have hmap := List.nodup_iff_injective_getElem.mp hnodup_q'
          have hlt1 : i.1 < ((qs ++ [x]).map (Submodule.Quotient.mk (p := S))).length := by
            simpa using i.isLt
          have hlt2 : j.1 < ((qs ++ [x]).map (Submodule.Quotient.mk (p := S))).length := by
            simpa using j.isLt
          have hget :
              ((qs ++ [x]).map (Submodule.Quotient.mk (p := S)))[i.1] =
                ((qs ++ [x]).map (Submodule.Quotient.mk (p := S)))[j.1] := by
            simpa only [List.getElem_map] using hij
          have hfin : (⟨i.1, hlt1⟩ :
              Fin ((qs ++ [x]).map (Submodule.Quotient.mk (p := S))).length) = ⟨j.1, hlt2⟩ :=
            hmap hget
          have hval : (⟨i.1, hlt1⟩ :
              Fin ((qs ++ [x]).map (Submodule.Quotient.mk (p := S))).length).1 =
              (⟨j.1, hlt2⟩ :
              Fin ((qs ++ [x]).map (Submodule.Quotient.mk (p := S))).length).1 :=
            congrArg Fin.val hfin
          exact Fin.ext hval
        have hcard := Fintype.card_le_of_injective _ hinj
        simpa [card_quotient_eq, hS, Fintype.card_fin] using hcard
      have hlt_len : vals.length < Fintype.card X := by
        rw [List.length_append, List.length_singleton] at hle_q'
        omega
      let avail : Finset X := Finset.univ.filter fun v : X ↦ v ∉ vals
      have hlen_app : ∀ v : X, (qs ++ [x]).length = (vals ++ [v]).length := by
        intro v; simp [hlen]
      have hsig_part :
          (Finset.univ.filter fun σ : ((Fin n → ZMod p) ⧸ S) ↪ X ↦
            (∀ (i : ℕ) (hi : i < qs.length),
              σ (Submodule.Quotient.mk qs[i]) = vals[i]'(hlen ▸ hi)) ∧
            (QueryComplexity.DTree.node x next).eval
              (fun y ↦ σ (Submodule.Quotient.mk y)) ≠ S).card =
          ∑ v ∈ avail,
            (Finset.univ.filter fun σ : ((Fin n → ZMod p) ⧸ S) ↪ X ↦
              (∀ (i : ℕ) (hi : i < (qs ++ [x]).length),
                σ (Submodule.Quotient.mk (qs ++ [x])[i]) =
                  (vals ++ [v])[i]'(hlen_app v ▸ hi)) ∧
              (next v).eval (fun y ↦ σ (Submodule.Quotient.mk y)) ≠ S).card := by
        have hbi :
            Finset.univ.filter (fun σ : ((Fin n → ZMod p) ⧸ S) ↪ X ↦
              (∀ (i : ℕ) (hi : i < qs.length),
                σ (Submodule.Quotient.mk qs[i]) = vals[i]'(hlen ▸ hi)) ∧
              (QueryComplexity.DTree.node x next).eval
                (fun y ↦ σ (Submodule.Quotient.mk y)) ≠ S) =
            avail.biUnion (fun v ↦
              Finset.univ.filter fun σ : ((Fin n → ZMod p) ⧸ S) ↪ X ↦
                (∀ (i : ℕ) (hi : i < (qs ++ [x]).length),
                  σ (Submodule.Quotient.mk (qs ++ [x])[i]) =
                    (vals ++ [v])[i]'(hlen_app v ▸ hi)) ∧
                (next v).eval (fun y ↦ σ (Submodule.Quotient.mk y)) ≠ S) := by
          ext σ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, avail]
          rw [QueryComplexity.DTree.eval_node]
          constructor
          · intro hpair
            have hpre := hpair.1
            have hne := hpair.2
            refine ⟨σ (Submodule.Quotient.mk x), ?_, ?_, hne⟩
            · rw [List.mem_iff_getElem]
              rintro ⟨i, hi, hval⟩
              have hiq : i < qs.length := hlen ▸ hi
              rw [← hpre i hiq] at hval
              have hqeq := σ.injective hval.symm
              exact hex i hiq ((Submodule.Quotient.eq S).mp hqeq)
            · intro i hi
              simp only [List.length_append, List.length_singleton] at hi
              rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hiq | rfl
              · simp only [List.getElem_append_left hiq, List.getElem_append_left (hlen ▸ hiq)]
                exact hpre i hiq
              · have hlhs : (qs ++ [x])[qs.length] = x := by simp
                have hrhs : (vals ++ [σ (Submodule.Quotient.mk x)])[qs.length]'(by simp [hlen]) =
                    σ (Submodule.Quotient.mk x) := by simp [hlen]
                rw [hlhs, hrhs]
          · intro hex_v
            have ⟨v, _, hpre, hne⟩ := hex_v
            have hσx : σ (Submodule.Quotient.mk x) = v := by
              have hlast := hpre qs.length (by simp)
              have hlhs : (qs ++ [x])[qs.length] = x := by simp
              have hrhs : (vals ++ [v])[qs.length]'(by simp [hlen]) = v := by simp [hlen]
              rwa [hlhs, hrhs] at hlast
            refine ⟨fun i hi ↦ ?_, hσx ▸ hne⟩
            have hi' : i < (qs ++ [x]).length := by simp; omega
            have hstep := hpre i hi'
            have hlhs : (qs ++ [x])[i] = qs[i] := List.getElem_append_left hi
            have hrhs :
                (vals ++ [v])[i]'(hlen_app v ▸ hi') = vals[i]'(hlen ▸ hi) :=
              List.getElem_append_left (hlen ▸ hi)
            rwa [hlhs, hrhs] at hstep
        rw [hbi, Finset.card_biUnion]
        intro v₁ _ v₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro σ h₁ h₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        have heq₁ := h₁.1 qs.length (by simp)
        have heq₂ := h₂.1 qs.length (by simp)
        have hx₁ : σ (Submodule.Quotient.mk x) = v₁ := by
          have hlhs : (qs ++ [x])[qs.length] = x := by simp
          have hrhs : (vals ++ [v₁])[qs.length]'(by simp [hlen]) = v₁ := by simp [hlen]
          rwa [hlhs, hrhs] at heq₁
        have hx₂ : σ (Submodule.Quotient.mk x) = v₂ := by
          have hlhs : (qs ++ [x])[qs.length] = x := by simp
          have hrhs : (vals ++ [v₂])[qs.length]'(by simp [hlen]) = v₂ := by simp [hlen]
          rwa [hlhs, hrhs] at heq₂
        exact hne (hx₁.symm.trans hx₂)
      have hpi_part :
          (Finset.univ.filter fun π : Fin (Fintype.card X) ≃ X ↦
            (∀ (i : ℕ) (hi : i < vals.length),
              π ⟨i, lt_of_lt_of_le hi (hlen ▸ hle_q.trans hX)⟩ = vals[i]) ∧
            (compileTreeToChar π (.node x next) (qs.zip vals)).eval (charFunc S) ≠ S).card =
          ∑ v ∈ avail,
            (Finset.univ.filter fun π : Fin (Fintype.card X) ≃ X ↦
              (∀ (i : ℕ) (hi : i < (vals ++ [v]).length),
                π ⟨i, lt_of_lt_of_le hi
                  (by rw [List.length_append, List.length_singleton]; exact hlt_len)⟩ =
                  (vals ++ [v])[i]) ∧
              (compileTreeToChar π (next v) ((qs ++ [x]).zip (vals ++ [v]))).eval
                (charFunc S) ≠ S).card := by
        have hbi :
            Finset.univ.filter (fun π : Fin (Fintype.card X) ≃ X ↦
              (∀ (i : ℕ) (hi : i < vals.length),
                π ⟨i, lt_of_lt_of_le hi (hlen ▸ hle_q.trans hX)⟩ = vals[i]) ∧
              (compileTreeToChar π (.node x next) (qs.zip vals)).eval (charFunc S) ≠ S) =
            avail.biUnion (fun v ↦
              Finset.univ.filter fun π : Fin (Fintype.card X) ≃ X ↦
                (∀ (i : ℕ) (hi : i < (vals ++ [v]).length),
                  π ⟨i, lt_of_lt_of_le hi
                    (by rw [List.length_append, List.length_singleton]; exact hlt_len)⟩ =
                    (vals ++ [v])[i]) ∧
                (compileTreeToChar π (next v) ((qs ++ [x]).zip (vals ++ [v]))).eval
                  (charFunc S) ≠ S) := by
          ext π
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
            avail]
          have hzip_len : (qs.zip vals).length = vals.length := by
            rw [List.length_zip, hlen, min_self]
          have hsim :
              (compileTreeToChar π (.node x next) (qs.zip vals)).eval (charFunc S) =
                (compileTreeToChar π (next (π ⟨vals.length, hlt_len⟩))
                  ((qs ++ [x]).zip (vals ++ [π ⟨vals.length, hlt_len⟩]))).eval (charFunc S) := by
            rw [compileTreeToChar_node]
            have hmiss_nil : ∀ qv ∈ qs.zip vals, qv ∉ qs.zip vals → x - qv.1 ∉ S :=
              fun _ h hc ↦ absurd h hc
            rcases simulateQuery_zip_eval π qs vals hlen (qs.zip vals) List.suffix_rfl x
                hmiss_nil (fun ans cl ↦ compileTreeToChar π (next ans) cl) with
              ⟨i, hi, hmem, _⟩ | ⟨_, hev⟩
            · exact absurd hmem (hex i hi)
            · rw [hev, dite_eq_left (hzip_len ▸ hlt_len)]
              have hzip_app : (qs.zip vals) ++ [(x, π ⟨(qs.zip vals).length, hzip_len ▸ hlt_len⟩)] =
                  (qs ++ [x]).zip (vals ++ [π ⟨vals.length, hlt_len⟩]) := by
                rw [List.zip_append hlen]
                simp [hzip_len]
              have hidx : (⟨(qs.zip vals).length, hzip_len ▸ hlt_len⟩ : Fin (Fintype.card X)) =
                  ⟨vals.length, hlt_len⟩ := Fin.ext hzip_len
              rw [hzip_app, hidx]
          constructor
          · intro hpair
            have hpre := hpair.1
            have hne := hpair.2
            rw [hsim] at hne
            refine ⟨π ⟨vals.length, hlt_len⟩, ?_, ?_, hne⟩
            · rw [List.mem_iff_getElem]
              rintro ⟨i, hi, hval⟩
              rw [← hpre i hi] at hval
              have heq := congrArg Fin.val (π.injective hval.symm)
              dsimp only at heq
              omega
            · intro i hi
              simp only [List.length_append, List.length_singleton] at hi
              rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
              · simp only [List.getElem_append_left hi']
                exact hpre i hi'
              · simp [List.getElem_append_right le_rfl]
          · intro hex_v
            have ⟨v, _, hpre, hne⟩ := hex_v
            have hπv : π ⟨vals.length, hlt_len⟩ = v := by
              have hlast := hpre vals.length (by simp)
              simpa [List.getElem_append_right le_rfl] using hlast
            refine ⟨fun i hi ↦ ?_, ?_⟩
            · have hi' : i < (vals ++ [v]).length := by simp; omega
              have hstep := hpre i hi'
              simpa [List.getElem_append_left hi] using hstep
            · rw [hsim, hπv]
              exact hne
        rw [hbi, Finset.card_biUnion]
        intro v₁ _ v₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro π h₁ h₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        have heq₁ := h₁.1 vals.length (by simp)
        have heq₂ := h₂.1 vals.length (by simp)
        have hπ₁ : π ⟨vals.length, hlt_len⟩ = v₁ := by
          simpa [List.getElem_append_right le_rfl] using heq₁
        have hπ₂ : π ⟨vals.length, hlt_len⟩ = v₂ := by
          simpa [List.getElem_append_right le_rfl] using heq₂
        exact hne (hπ₁.symm.trans hπ₂)
      rw [hsig_part, hpi_part, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hv_not : v ∉ vals := (Finset.mem_filter.mp hv).2
      have hnodup_v' : (vals ++ [v]).Nodup := by
        rw [List.nodup_append]
        refine ⟨hnodup_v, List.nodup_singleton _, fun _ ha _ hb heq ↦ ?_⟩
        rw [List.mem_singleton] at hb
        subst hb heq
        exact hv_not ha
      exact ih v (qs ++ [x]) (vals ++ [v]) (hlen_app v) hnodup_q' hnodup_v' hle_q'

/-- Soundness and quadratic cost bound for `Papers.arxiv_1907_07367.compileTreeToChar`: for any
prime $p$, $k \le n$, rank-$k$ subspace $S \le \mathbb{F}_p^n$, permutation
$\pi : \mathrm{Fin}\,|X| \simeq X$ with $p^{n - k} \le |X|$, and deterministic $\mathsf{GSP}$ tree
$T$, there exists a valid $\mathsf{GSP}(p, n, k)$ oracle $f$ with hidden subgroup $S$ on which
`compileTreeToChar π T []` matches $T.\mathrm{eval}(f)$ and issues at most
$T.\mathrm{cost}(f)(T.\mathrm{cost}(f) - 1)/2$ queries to `charFunc S`. -/
theorem compileTreeToChar_exists_cost_le {X : Type*} [Fintype X]
    (π : Fin (Fintype.card X) ≃ X) (hX : p ^ (n - k) ≤ Fintype.card X)
    (T : QueryComplexity.DTree (Fin n → ZMod p) X (Submodule (ZMod p) (Fin n → ZMod p)))
    {S : Submodule (ZMod p) (Fin n → ZMod p)} (hS : Module.finrank (ZMod p) S = k) :
    ∃ f : (Fin n → ZMod p) → X,
      IsGSPFunction p n k S f ∧
      (compileTreeToChar π T []).eval (charFunc S) = T.eval f ∧
      (compileTreeToChar π T []).cost (charFunc S) ≤ T.cost f * (T.cost f - 1) / 2 := by
  obtain ⟨_, _, _, _, ⟨f, hf, _, heval, hcost⟩, _⟩ :=
    compileTreeToChar_spec π hX T hS [] (classesInv_nil _ _)
      (fun _ h ↦ False.elim (List.not_mem_nil h))
  refine ⟨f, hf, heval, ?_⟩
  simpa only [List.length_nil, zero_mul, zero_add] using hcost

/-- Error-averaging bridge for `Papers.arxiv_1907_07367.compileTreeToChar`: for any prime $p$,
$k \le n$, rank-$k$ subspace $S \le \mathbb{F}_p^n$ with $p^{n - k} \le |X|$, and deterministic
decision tree $T$, counting errors over all permutations $\pi : \mathrm{Fin}\,|X| \simeq X$ equals
$(|X| - p^{n - k})!$ times the error count of $T$ over all injective quotient maps
$\sigma : (\mathbb{F}_p^n / S) \hookrightarrow X$. -/
theorem compileTreeToChar_error_card_eq {X : Type*} [Fintype X]
    (hX : p ^ (n - k) ≤ Fintype.card X)
    {S : Submodule (ZMod p) (Fin n → ZMod p)} (hS : Module.finrank (ZMod p) S = k)
    (T : QueryComplexity.DTree (Fin n → ZMod p) X (Submodule (ZMod p) (Fin n → ZMod p))) :
    Nat.factorial (Fintype.card X - p ^ (n - k)) *
        Nat.card {σ : ((Fin n → ZMod p) ⧸ S) ↪ X //
          T.eval (fun x ↦ σ (Submodule.Quotient.mk x)) ≠ S} =
      Nat.card {π : Fin (Fintype.card X) ≃ X //
        (compileTreeToChar π T []).eval (charFunc S) ≠ S} := by
  classical
  suffices hgen :
      ∀ (s₁ : Finset (((Fin n → ZMod p) ⧸ S) ↪ X))
        (s₂ : Finset (Fin (Fintype.card X) ≃ X)),
        Nat.factorial (Fintype.card X - p ^ (n - k)) * s₁.card = s₂.card →
        (∀ σ, σ ∈ s₁ ↔ T.eval (fun x ↦ σ (Submodule.Quotient.mk x)) ≠ S) →
        (∀ π, π ∈ s₂ ↔ (compileTreeToChar π T []).eval (charFunc S) ≠ S) →
        Nat.factorial (Fintype.card X - p ^ (n - k)) *
            Nat.card {σ : ((Fin n → ZMod p) ⧸ S) ↪ X //
              T.eval (fun x ↦ σ (Submodule.Quotient.mk x)) ≠ S} =
          Nat.card {π : Fin (Fintype.card X) ≃ X //
            (compileTreeToChar π T []).eval (charFunc S) ≠ S} by
    exact hgen _ _
      (compileTreeToChar_error_avg hX hS T [] [] rfl List.nodup_nil List.nodup_nil (Nat.zero_le _))
      (fun σ ↦ by simp) (fun π ↦ by simp)
  intro s₁ s₂ hcard hs₁ hs₂
  have e₁ : ↥s₁ ≃ {σ : ((Fin n → ZMod p) ⧸ S) ↪ X //
      T.eval (fun x ↦ σ (Submodule.Quotient.mk x)) ≠ S} :=
    ⟨fun ⟨σ, h⟩ ↦ ⟨σ, (hs₁ σ).mp h⟩, fun ⟨σ, h⟩ ↦ ⟨σ, (hs₁ σ).mpr h⟩,
      fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  have e₂ : ↥s₂ ≃ {π : Fin (Fintype.card X) ≃ X //
      (compileTreeToChar π T []).eval (charFunc S) ≠ S} :=
    ⟨fun ⟨π, h⟩ ↦ ⟨π, (hs₂ π).mp h⟩, fun ⟨π, h⟩ ↦ ⟨π, (hs₂ π).mpr h⟩,
      fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  rw [← Nat.card_congr e₁, ← Nat.card_congr e₂, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_coe, Fintype.card_coe]
  exact hcard

end CharFunctionReduction

end Papers.arxiv_1907_07367

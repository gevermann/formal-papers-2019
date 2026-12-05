module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Hetzl, Jannik Vierling, "Clause Set
   Cycles and Induction", arXiv:1910.03917, https://arxiv.org/abs/1910.03917, DOI:
   https://doi.org/10.23638/LMCS-16(4:11)2020 (LMCS 16(4:11), 2020). Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1910_03917.TriangularSeparation

/-!
# The $n$-Clause Calculus: A Case Study

This module formalizes Section 5 of *Clause Set Cycles and Induction*
(`DOI: 10.23638/LMCS-16(4:11)2020`, `arXiv:1910.03917`),
connecting Kersani–Peltier's $n$-clause calculus to clause set cycles and separating $n$-clause
cycle refutability from open induction $I\mathrm{Open}(L)$:
- the admissible $n$-clause language condition `IsNLanguage`, $n$-clauses (`NClause`), and
  $n$-clause sets (`NClauseSet`, supporting both non-$\mathsf{nat}$ equalities/disequalities and
  $\eta$-free relation literals as used in `(C1)`–`(C3)`);
- the descent operator $\downarrow_i$ (`Definition 5.1`, `NClause.down`, `NClauseSet.down`);
- cancellation $S{\downarrow_j}(s^j \eta) \vdash S(\eta)$ (`Lemma 5.2`) and its converse under
  successor injectivity (`Lemma 5.3`);
- cycles and refutability by an $n$-clause cycle (`Definition 5.4`, `IsNCycle`,
  `RefutedByNCycle`), and abstraction into clause set cycles (`Proposition 5.5`);
- the two-sorted triangular $n$-clause set `(C1)`–`(C3)` (`nClauseSetS`) refutable by an
  $n$-clause cycle (`Lemma 5.6`) yet unrefutable in open induction (`Proposition 5.7`), yielding
  the non-inclusion of $n$-clause cycles in open induction (`Corollary 5.8`).

## Main declarations

- `Papers.arxiv_1910_03917.IsNLanguage`, `NBodyLit`, `NClause`, `NClauseSet`: admissible
  languages and syntactic $n$-clauses.
- `Papers.arxiv_1910_03917.NClause.down`, `NClauseSet.down`: descent operator $\downarrow_i$
  (`Definition 5.1`).
- `Papers.arxiv_1910_03917.nClauseSet_down_inflate_proves`: `Lemma 5.2`.
- `Papers.arxiv_1910_03917.succInjSentence`, `nClauseSet_succInj_inflate_to_down`: `Lemma 5.3`.
- `Papers.arxiv_1910_03917.IsNCycle`, `RefutedByNCycle`: `Definition 5.4`.
- `Papers.arxiv_1910_03917.refutedByClauseSetCycle_of_refutedByNCycle`: `Proposition 5.5`.
- `Papers.arxiv_1910_03917.NExSort`, `nExLang`, `nExNatLang`, `nClauseSetS`,
  `isNLanguage_nExNatLang`, `s_refuted_by_nCycle`: `Lemma 5.6`.
- `Papers.arxiv_1910_03917.nClauseSetS_not_provable_in_iOpen`: `Proposition 5.7`.
- `Papers.arxiv_1910_03917.nClause_cycles_not_contained_in_open_induction`: `Corollary 5.8`.

## Source correspondence

- Paper: `paper.tex` (`DOI: 10.23638/LMCS-16(4:11)2020`, `arXiv:1910.03917`, updated `2020-11-27`)
- Section 5 (`\label{sec:orga779b6c}`, lines 730–871): Definition 5.1, Lemma 5.2, Lemma 5.3,
  Definition 5.4, Proposition 5.5,
  Lemma 5.6, Proposition 5.7, and Corollary 5.8.
-/

public section

open FirstOrder FirstOrder.MSLanguage

namespace Papers.arxiv_1910_03917

universe u v w z₁

/-! ### 1. Admissible Languages, $n$-Clauses, and Descent Operator (`Definition 5.1`) -/

section NClauses

/-- Language admissibility condition of Section 5 (`paper.tex` lines 740–741):
`L` contains at least one sort distinct from `N.nat`, and the only function symbols of range
`N.nat` are `N.zero` and `N.succ`. -/
structure IsNLanguage {S : Type w} {L : MSLanguage.{u, v, w} S}
    (N : NatSortLanguage S L) : Prop where
  /-- There exists at least one sort `ι ≠ N.nat`. -/
  exists_other_sort : ∃ ι : S, ι ≠ N.nat
  /-- No function symbol of arity `≥ 2` has range `N.nat`. -/
  no_arity_ge_two : ∀ {n : ℕ} {σ : Fin n → S}, 2 ≤ n → IsEmpty (L.Functions n σ N.nat)
  /-- The only `0`-ary function symbol of range `N.nat` is `N.zero`. -/
  arity_zero_eq : ∀ {σ : Fin 0 → S} (f : L.Functions 0 σ N.nat),
    ∃ hσ : σ = Fin.elim0, f = hσ ▸ N.zero
  /-- The only `1`-ary function symbol of range `N.nat` is `N.succ`. -/
  arity_one_eq : ∀ {σ : Fin 1 → S} (f : L.Functions 1 σ N.nat),
    ∃ hσ : σ = ![N.nat], f = hσ ▸ N.succ

/-- An `η`-free body literal `C(x⃗)` of an `n`-clause: an equality/disequality of sort `≠ N.nat`
or a relation literal on `η`-free terms (`paper.tex` lines 742, 830–832). -/
inductive NBodyLit {S : Type w} {L : MSLanguage.{u, v, w} S} (N : NatSortLanguage S L)
    (Δ : List S) : Type (max u v w)
  | posEq {s : S} (_hs : s ≠ N.nat)
      (t₁ t₂ : L.MSTerm (fun r ↦ Empty ⊕ BVar Δ r) s) : NBodyLit N Δ
  | negEq {s : S} (_hs : s ≠ N.nat)
      (t₁ t₂ : L.MSTerm (fun r ↦ Empty ⊕ BVar Δ r) s) : NBodyLit N Δ
  | posRel {n : ℕ} {σ : Fin n → S} (R : L.Relations n σ)
      (ts : ∀ i, L.MSTerm (fun r ↦ Empty ⊕ BVar Δ r) (σ i)) : NBodyLit N Δ
  | negRel {n : ℕ} {σ : Fin n → S} (R : L.Relations n σ)
      (ts : ∀ i, L.MSTerm (fun r ↦ Empty ⊕ BVar Δ r) (σ i)) : NBodyLit N Δ

/-- Converts a body literal into an `L`-literal over `ParamVar N.nat ⊕ BVar Δ`. -/
def NBodyLit.toLiteral {S : Type w} {L : MSLanguage.{u, v, w} S} {N : NatSortLanguage S L}
    {Δ : List S} : NBodyLit N Δ → Literal N Δ
  | .posEq _ t₁ t₂ =>
    .posEq (t₁.relabel fun _ ↦ Sum.map Empty.elim id)
      (t₂.relabel fun _ ↦ Sum.map Empty.elim id)
  | .negEq _ t₁ t₂ =>
    .negEq (t₁.relabel fun _ ↦ Sum.map Empty.elim id)
      (t₂.relabel fun _ ↦ Sum.map Empty.elim id)
  | .posRel R ts =>
    .posRel R (fun i ↦ (ts i).relabel fun _ ↦ Sum.map Empty.elim id)
  | .negRel R ts =>
    .negRel R (fun i ↦ (ts i).relabel fun _ ↦ Sum.map Empty.elim id)

/-- An `n`-clause `∀ Δ, (⋁ t ∈ constraints, η ≠ t) ∨ (⋁ l ∈ body, l)` (`paper.tex` line 742). -/
structure NClause {S : Type w} {L : MSLanguage.{u, v, w} S} (N : NatSortLanguage S L) :
    Type (max u v w) where
  /-- Universally quantified bound-variable sorts `Δ`. -/
  vars : List S
  /-- `η`-free constraint terms `t(x⃗) : N.nat` yielding disequalities `η ≠ t(x⃗)`. -/
  constraints : List (L.MSTerm (fun r ↦ Empty ⊕ BVar vars r) N.nat)
  /-- `η`-free body literals `C(x⃗)`. -/
  body : List (NBodyLit N vars)

/-- Converts an `n`-clause to a `Clause N`. -/
def NClause.toClause {S : Type w} {L : MSLanguage.{u, v, w} S} {N : NatSortLanguage S L}
    (C : NClause N) : Clause N :=
  ⟨C.vars,
    (C.constraints.map fun t ↦
      Literal.negEq (.var (.inl .eta)) (t.relabel fun _ ↦ Sum.map Empty.elim id)) ++
    C.body.map NBodyLit.toLiteral⟩

/-- An `n`-clause set `⋀ᵢ Cᵢ` (`paper.tex` line 744). -/
abbrev NClauseSet {S : Type w} {L : MSLanguage.{u, v, w} S} (N : NatSortLanguage S L) :
    Type (max u v w) := List (NClause N)

/-- Converts an `n`-clause set to a `ClauseSet N`. -/
def NClauseSet.toClauseSet {S : Type w} {L : MSLanguage.{u, v, w} S} {N : NatSortLanguage S L}
    (R : NClauseSet N) : ClauseSet N :=
  R.map NClause.toClause

/-- Descent operator `C↓_i` (`Definition 5.1`): replaces each constraint term
`t` by `s^i(t)` while keeping the body unchanged. -/
def NClause.down {S : Type w} {L : MSLanguage.{u, v, w} S} {N : NatSortLanguage S L}
    (C : NClause N) (i : ℕ) : NClause N :=
  ⟨C.vars, C.constraints.map (iterFunc N.succ i), C.body⟩

/-- Descent operator `S↓_i` on an `n`-clause set (`Definition 5.1`). -/
def NClauseSet.down {S : Type w} {L : MSLanguage.{u, v, w} S} {N : NatSortLanguage S L}
    (R : NClauseSet N) (i : ℕ) : NClauseSet N :=
  R.map (fun C ↦ C.down i)

/-! ### 2. Cancellation and Successor Injectivity (`Lemma 5.2` and `Lemma 5.3`) -/

private lemma realize_relabel_emptyElim {S : Type w} {L : MSLanguage.{u, v, w} S}
    {N : NatSortLanguage S L} {Δ : List S} {M : S → Type*} [L.MSStructure M]
    (a : M N.nat) (xs : ∀ ⦃s⦄, BVar Δ s → M s) {s : S}
    (t : L.MSTerm (fun r ↦ Empty ⊕ BVar Δ r) s) :
    (t.relabel fun _ ↦ Sum.map Empty.elim id).realize
      (fun r ↦ Sum.elim (paramVal a r) (@xs r)) =
    t.realize (fun r ↦ Sum.elim Empty.elim (@xs r)) := by
  simp only [MSTerm.realize_relabel]
  congr 1; funext _ x; rcases x with e | _
  · exact Empty.elim e
  · rfl

private lemma realize_nBodyLit_independent {S : Type w} {L : MSLanguage.{u, v, w} S}
    {N : NatSortLanguage S L} {Δ : List S} {M : S → Type*} [L.MSStructure M]
    (a b : M N.nat) (xs : ∀ ⦃s⦄, BVar Δ s → M s) (l : NBodyLit N Δ) :
    l.toLiteral.toFormula.Realize (paramVal a) xs ↔
      l.toLiteral.toFormula.Realize (paramVal b) xs := by
  cases l <;>
    simp only [NBodyLit.toLiteral, Literal.toFormula_posEq, Literal.toFormula_negEq,
      Literal.toFormula_posRel, Literal.toFormula_negRel, MSBoundedFormula.realize_not,
      MSBoundedFormula.realize_equal, MSBoundedFormula.realize_rel, realize_relabel_emptyElim]

private lemma NClause.realize_toClause {S : Type w} {L : MSLanguage.{u, v, w} S}
    {N : NatSortLanguage S L} {M : S → Type*} [L.MSStructure M] (a : M N.nat)
    (C : NClause N) :
    C.toClause.toFormula.Realize (paramVal a) ↔
      ∀ xs : ∀ ⦃s⦄, BVar C.vars s → M s,
        (∃ t ∈ C.constraints, a ≠ t.realize (fun r ↦ Sum.elim Empty.elim (@xs r))) ∨
        (∃ l ∈ C.body, l.toLiteral.toFormula.Realize (paramVal a) xs) := by
  rw [NClause.toClause, Clause.realize_toFormula]
  refine forall_congr' fun xs ↦ ?_
  constructor
  · rintro ⟨l, hl, hsat⟩
    rcases List.mem_append.mp hl with hC | hB
    · rcases List.mem_map.mp hC with ⟨t, ht, rfl⟩
      refine Or.inl ⟨t, ht, ?_⟩
      rw [Literal.toFormula_negEq, MSBoundedFormula.realize_not,
        MSBoundedFormula.realize_equal] at hsat
      simpa only [MSTerm.realize_var, Sum.elim_inl, paramVal_eta,
        realize_relabel_emptyElim] using hsat
    · rcases List.mem_map.mp hB with ⟨bl, hbl, rfl⟩
      exact Or.inr ⟨bl, hbl, hsat⟩
  · rintro (⟨t, ht, hne⟩ | ⟨bl, hbl, hsat⟩)
    · refine ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨t, ht, rfl⟩), ?_⟩
      rw [Literal.toFormula_negEq, MSBoundedFormula.realize_not,
        MSBoundedFormula.realize_equal]
      simpa only [MSTerm.realize_var, Sum.elim_inl, paramVal_eta,
        realize_relabel_emptyElim] using hne
    · exact ⟨bl.toLiteral, List.mem_append_right _ (List.mem_map.mpr ⟨bl, hbl, rfl⟩), hsat⟩

private lemma NClauseSet.realize_toClauseSet {S : Type w} {L : MSLanguage.{u, v, w} S}
    {N : NatSortLanguage S L} {M : S → Type*} [L.MSStructure M] (a : M N.nat)
    (R : NClauseSet N) :
    R.toClauseSet.toFormula.Realize (paramVal a) ↔
      ∀ C ∈ R, C.toClause.toFormula.Realize (paramVal a) := by
  rw [ClauseSet.realize_toFormula]
  simp only [NClauseSet.toClauseSet, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]

private lemma NClause.realize_down {S : Type w} {L : MSLanguage.{u, v, w} S}
    {N : NatSortLanguage S L} {M : S → Type*} [L.MSStructure M] (a : M N.nat)
    (C : NClause N) (j : ℕ) :
    (C.down j).toClause.toFormula.Realize (paramVal a) ↔
      ∀ xs : ∀ ⦃s⦄, BVar C.vars s → M s,
        (∃ t ∈ C.constraints,
          a ≠ (N.succVal)^[j] (t.realize (fun r ↦ Sum.elim Empty.elim (@xs r)))) ∨
        (∃ l ∈ C.body, l.toLiteral.toFormula.Realize (paramVal a) xs) := by
  rw [NClause.down, NClause.realize_toClause]
  simp only [List.mem_map, exists_exists_and_eq_and, N.realize_iterFunc_succ]

private lemma NClauseSet.realize_down {S : Type w} {L : MSLanguage.{u, v, w} S}
    {N : NatSortLanguage S L} {M : S → Type*} [L.MSStructure M] (a : M N.nat)
    (R : NClauseSet N) (j : ℕ) :
    (R.down j).toClauseSet.toFormula.Realize (paramVal a) ↔
      ∀ C ∈ R, ∀ xs : ∀ ⦃s⦄, BVar C.vars s → M s,
        (∃ t ∈ C.constraints,
          a ≠ (N.succVal)^[j] (t.realize (fun r ↦ Sum.elim Empty.elim (@xs r)))) ∨
        (∃ l ∈ C.body, l.toLiteral.toFormula.Realize (paramVal a) xs) := by
  rw [NClauseSet.realize_toClauseSet]
  simp only [NClauseSet.down, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  exact forall₂_congr fun C _ ↦ NClause.realize_down a C j

/-- Semantic cancellation (`Lemma 5.2`): `(S↓_j)(s^j η)` implies `S(η)` in any structure `M`. -/
lemma nClauseSet_down_inflate_realize {S : Type w} {L : MSLanguage.{u, v, w} S}
    {N : NatSortLanguage S L} (R : NClauseSet N) (j : ℕ)
    {M : S → Type*} [L.MSStructure M] (a : M N.nat) :
    ((R.down j).toClauseSet.substParam (iterFunc N.succ j (.var .eta))).toFormula.Realize
        (paramVal a) →
      R.toClauseSet.toFormula.Realize (paramVal a) := by
  rw [ClauseSet.realize_substParam, N.realize_iterFunc_succ, MSTerm.realize_var, paramVal_eta,
    NClauseSet.realize_down, NClauseSet.realize_toClauseSet]
  intro h C hC
  rw [NClause.realize_toClause]
  intro xs
  rcases h C hC xs with ⟨t, ht, hne⟩ | ⟨l, hl, hsat⟩
  · refine Or.inl ⟨t, ht, fun heq ↦ hne ?_⟩
    exact congrArg (N.succVal^[j]) heq
  · exact Or.inr ⟨l, hl, (realize_nBodyLit_independent _ a xs l).mp hsat⟩

/-- **Lemma 5.2**:
for every `n`-clause set `S(η)` and `j : ℕ`, `S↓_j(s^j η) ⊢ S(η)`. -/
theorem nClauseSet_down_inflate_proves {S : Type w} {L : MSLanguage.{u, v, w} S}
    {N : NatSortLanguage S L} (R : NClauseSet N) (j : ℕ) :
    MSTheory.MSProves (∅ : L.MSTheory)
      ((((R.down j).toClauseSet.substParam
        (iterFunc N.succ j (.var .eta))).toOpenNatFormula ⟹
          R.toClauseSet.toOpenNatFormula).all N.nat) := by
  have _ : Nonempty S := ⟨N.nat⟩
  rw [msProves_iff_modelsNonempty, modelsNonempty_iff]
  intro M _ _ _ v xs
  have hv : v = fun _ ↦ Empty.elim := funext fun _ ↦ funext fun e ↦ Empty.elim e
  rw [BVar.eq_elimNil xs, hv]
  simp only [MSBoundedFormula.realize_all, MSBoundedFormula.realize_imp,
    ClauseSet.realize_toOpenNatFormula]
  intro a
  exact nClauseSet_down_inflate_realize R j a

/-- Successor injectivity sentence `∀ x y, s(x) = s(y) → x = y`. -/
def succInjSentence {S : Type w} {L : MSLanguage.{u, v, w} S}
    (N : NatSortLanguage S L) : L.MSSentence :=
  ((.equal (N.succTerm (.var (.inr (.succ .zero)))) (N.succTerm (.var (.inr .zero))) ⟹
    .equal (.var (.inr (.succ .zero))) (.var (.inr .zero))).all N.nat).all N.nat

lemma realize_succInjSentence {S : Type w} {L : MSLanguage.{u, v, w} S}
    {N : NatSortLanguage S L} {M : S → Type*} [L.MSStructure M] :
    M ⊨ succInjSentence N ↔ Function.Injective (N.succVal (M := M)) := by
  rw [succInjSentence, MSSentence.realize_iff]
  simp only [MSBoundedFormula.realize_all, MSBoundedFormula.realize_imp,
    MSBoundedFormula.realize_equal, NatSortLanguage.realize_succTerm, MSTerm.realize_var,
    Sum.elim_inr, BVar.cons_succ, BVar.cons_zero]
  exact ⟨fun h x y hxy ↦ h x y hxy, fun h x y hxy ↦ h hxy⟩

/-- **Lemma 5.3**: under successor injectivity,
`∀ x y (s(x) = s(y) → x = y), S(η) ⊢ S↓_j(s^j η)`. -/
theorem nClauseSet_succInj_inflate_to_down {S : Type w} {L : MSLanguage.{u, v, w} S}
    {N : NatSortLanguage S L} (R : NClauseSet N) (j : ℕ) :
    MSTheory.MSProves ({succInjSentence N} : L.MSTheory)
      ((R.toClauseSet.toOpenNatFormula ⟹
        ((R.down j).toClauseSet.substParam
          (iterFunc N.succ j (.var .eta))).toOpenNatFormula).all N.nat) := by
  have _ : Nonempty S := ⟨N.nat⟩
  rw [msProves_iff_modelsNonempty, modelsNonempty_iff]
  intro M _ _ hM v xs
  have hInj : Function.Injective (N.succVal (M := M)) :=
    realize_succInjSentence.mp (hM (succInjSentence N) (Set.mem_singleton _))
  have hv : v = fun _ ↦ Empty.elim := funext fun _ ↦ funext fun e ↦ Empty.elim e
  rw [BVar.eq_elimNil xs, hv]
  simp only [MSBoundedFormula.realize_all, MSBoundedFormula.realize_imp,
    ClauseSet.realize_toOpenNatFormula, ClauseSet.realize_substParam, N.realize_iterFunc_succ,
    MSTerm.realize_var, paramVal_eta]
  intro a hRa
  rw [NClauseSet.realize_down]
  rw [NClauseSet.realize_toClauseSet] at hRa
  intro C hC xs'
  rcases (NClause.realize_toClause a C).mp (hRa C hC) xs' with ⟨t, ht, hne⟩ | ⟨l, hl, hsat⟩
  · refine Or.inl ⟨t, ht, fun heq ↦ hne ?_⟩
    exact (hInj.iterate j) heq
  · exact Or.inr ⟨l, hl, (realize_nBodyLit_independent a _ xs' l).mp hsat⟩

/-! ### 3. Cycles in the $n$-Clause Calculus (`Definition 5.4` and `Proposition 5.5`) -/

/-- A triple `(i, j, S)` is an `n`-clause cycle for `R` (`Definition 5.4`) if
`1 ≤ j`, `S ⊆ R`, `S ⊢ η ≠ numeral k` for `i ≤ k < i + j`, and `S ⊢ S↓_j`. -/
structure IsNCycle {S : Type w} {L : MSLanguage.{u, v, w} S} {N : NatSortLanguage S L}
    (R : NClauseSet N) (i j : ℕ) (CSet : NClauseSet N) : Prop where
  /-- Step `j` is positive (`j > 0`). -/
  stepPos : 1 ≤ j
  /-- Cycle subset `S ⊆ R`. -/
  subset : CSet ⊆ R
  /-- Base cases `S ⊢ η ≠ numeral k` for `k = i, …, i + j - 1`. -/
  base : ∀ k, i ≤ k → k < i + j →
    MSTheory.MSProves (∅ : L.MSTheory)
      ((CSet.toClauseSet.toOpenNatFormula ⟹
        ∼(.equal (.var (.inr .zero)) (N.numeral k))).all N.nat)
  /-- Cyclic step `S ⊢ S↓_j`. -/
  step :
    MSTheory.MSProves (∅ : L.MSTheory)
      ((CSet.toClauseSet.toOpenNatFormula ⟹
        (CSet.down j).toClauseSet.toOpenNatFormula).all N.nat)

/-- An `n`-clause set `R(η)` is refuted by an `n`-clause cycle if there exists a cycle
`(i, j, S)` for `R` such that `R ⊢ η ≠ numeral k` for all `k < i` (`Definition 5.4`). -/
def RefutedByNCycle {S : Type w} {L : MSLanguage.{u, v, w} S} {N : NatSortLanguage S L}
    (R : NClauseSet N) : Prop :=
  ∃ (i j : ℕ) (CSet : NClauseSet N), IsNCycle R i j CSet ∧
    ∀ k < i,
      MSTheory.MSProves (∅ : L.MSTheory)
        ((R.toClauseSet.toOpenNatFormula ⟹
          ∼(.equal (.var (.inr .zero)) (N.numeral k))).all N.nat)

/-- **Proposition 5.5**: every `n`-clause set refuted by a cycle is refuted by a
clause set cycle. -/
theorem refutedByClauseSetCycle_of_refutedByNCycle {S : Type w} {L : MSLanguage.{u, v, w} S}
    {N : NatSortLanguage S L} {R : NClauseSet N} (h : RefutedByNCycle R) :
    RefutedByClauseSetCycle N R.toClauseSet := by
  have _ : Nonempty S := ⟨N.nat⟩
  obtain ⟨i, j, CSet, hCyc, hRBase⟩ := h
  refine refutedByClauseSetCycle_of_offset_step
    ((refutedByClauseSetCycleWithOffsetStep_iff N R.toClauseSet).mpr
      ⟨CSet.toClauseSet, i, j, i, ⟨hCyc.stepPos, ?_, ?_⟩, ?_, ?_⟩)
  · intro k hk M _ _ hSat
    have hBase := (modelsNonempty_iff (∅ : L.MSTheory) _).mp
      ((msProves_iff_modelsNonempty ∅ _).mp
        (hCyc.base (k + i) (Nat.le_add_left i k) (by omega)))
        M (fun _ h ↦ nomatch h) (fun _ ↦ Empty.elim) BVar.elimNil
    simp only [MSBoundedFormula.realize_all, MSBoundedFormula.realize_imp,
      ClauseSet.realize_toOpenNatFormula, MSBoundedFormula.realize_not,
      MSBoundedFormula.realize_equal, MSTerm.realize_var, Sum.elim_inr, BVar.cons_zero,
      NatSortLanguage.realize_numeral] at hBase
    exact hBase ((N.succVal (M := M))^[k + i] (N.zeroVal (M := M))) hSat rfl
  · intro M _ _ a hSat
    have hStep := (modelsNonempty_iff (∅ : L.MSTheory) _).mp
      ((msProves_iff_modelsNonempty ∅ _).mp hCyc.step)
        M (fun _ h ↦ nomatch h) (fun _ ↦ Empty.elim) BVar.elimNil
    simp only [MSBoundedFormula.realize_all, MSBoundedFormula.realize_imp,
      ClauseSet.realize_toOpenNatFormula] at hStep
    have hDown := hStep ((N.succVal)^[i + j] a) hSat
    have hShift : ((CSet.down j).toClauseSet.substParam
        (iterFunc N.succ j (.var .eta))).toFormula.Realize
        (paramVal ((N.succVal)^[i] a)) := by
      rw [ClauseSet.realize_substParam, N.realize_iterFunc_succ, MSTerm.realize_var, paramVal_eta]
      convert hDown using 2
      rw [← Function.iterate_add_apply, Nat.add_comm j i]
    exact nClauseSet_down_inflate_realize CSet j ((N.succVal)^[i] a) hShift
  · intro k hk M _ _ hSat
    have hBase := (modelsNonempty_iff (∅ : L.MSTheory) _).mp
      ((msProves_iff_modelsNonempty ∅ _).mp (hRBase k hk))
        M (fun _ h ↦ nomatch h) (fun _ ↦ Empty.elim) BVar.elimNil
    simp only [MSBoundedFormula.realize_all, MSBoundedFormula.realize_imp,
      ClauseSet.realize_toOpenNatFormula, MSBoundedFormula.realize_not,
      MSBoundedFormula.realize_equal, MSTerm.realize_var, Sum.elim_inr, BVar.cons_zero,
      NatSortLanguage.realize_numeral] at hBase
    exact hBase ((N.succVal (M := M))^[k] (N.zeroVal (M := M))) hSat rfl
  · intro M _ _ a hRa
    rw [ClauseSet.realize_toFormula] at hRa ⊢
    intro φ hφ
    rcases List.mem_map.mp hφ with ⟨C, hC, rfl⟩
    exact hRa C.toClause (List.mem_map.mpr ⟨C, hCyc.subset hC, rfl⟩)

end NClauses

/-! ### 4. Separation from Open Induction (`Lemma 5.6`, `Proposition 5.7`, `Corollary 5.8`) -/

section NSeparation

/-- Sorts `nat` and `ι` of the two-sorted $n$-clause language (`paper.tex` line 826). -/
inductive NExSort : Type
  | nat
  | iota
  deriving DecidableEq

private def nExSortEquivFin2 : Fin 2 ≃ NExSort where
  toFun
    | ⟨0, _⟩ => .nat
    | ⟨1, _⟩ => .iota
  invFun
    | .nat => 0
    | .iota => 1
  left_inv i := by fin_cases i <;> rfl
  right_inv s := by cases s <;> rfl

instance instFiniteNExSort : Finite NExSort :=
  Finite.of_equiv (Fin 2) nExSortEquivFin2

/-- Function symbols `0 : nat`, `s : nat → nat`, `+ : nat × ι → ι`, `c : ι`
(`paper.tex` line 826). -/
inductive NExFunc : (n : ℕ) → (Fin n → NExSort) → NExSort → Type
  | zero : NExFunc 0 Fin.elim0 .nat
  | succ : NExFunc 1 ![NExSort.nat] .nat
  | add : NExFunc 2 ![NExSort.nat, NExSort.iota] .iota
  | c : NExFunc 0 Fin.elim0 .iota

/-- Binary relation symbol `▷ : nat × ι` (`paper.tex` line 826). -/
inductive NExRel : (n : ℕ) → (Fin n → NExSort) → Type
  | tri : NExRel 2 ![NExSort.nat, NExSort.iota]

/-- Two-sorted language `L = {0, s, +, c, ▷}` (`paper.tex` lines 826–827). -/
abbrev nExLang : MSLanguage.{0, 0, 0} NExSort where
  Functions := NExFunc
  Relations := NExRel

/-- Natural-number sort structure on `nExLang`. -/
abbrev nExNatLang : NatSortLanguage NExSort nExLang where
  nat := .nat
  zero := NExFunc.zero
  succ := NExFunc.succ

private def pairNatIota {F : NExSort → Sort*} (a : F .nat) (b : F .iota) :
    ∀ i : Fin 2, F (![NExSort.nat, NExSort.iota] i)
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b

private def nExZero {α : NExSort → Type z₁} : nExLang.MSTerm α .nat :=
  nExNatLang.zeroTerm

private def nExSucc {α : NExSort → Type z₁} (t : nExLang.MSTerm α .nat) :
    nExLang.MSTerm α .nat :=
  nExNatLang.succTerm t

private def nExAdd {α : NExSort → Type z₁}
    (t₁ : nExLang.MSTerm α .nat) (t₂ : nExLang.MSTerm α .iota) : nExLang.MSTerm α .iota :=
  .func (L := nExLang) NExFunc.add (pairNatIota t₁ t₂)

private def nExC {α : NExSort → Type z₁} : nExLang.MSTerm α .iota :=
  .func (L := nExLang) NExFunc.c (fun i : Fin 0 ↦ i.elim0)

private def nExZeroVal (M : NExSort → Type u) [nExLang.MSStructure M] : M .nat :=
  nExNatLang.zeroVal

private def nExSuccVal (M : NExSort → Type u) [nExLang.MSStructure M] (a : M .nat) : M .nat :=
  nExNatLang.succVal a

private def nExAddVal (M : NExSort → Type u) [nExLang.MSStructure M]
    (a : M .nat) (b : M .iota) : M .iota :=
  MSStructure.funMap (L := nExLang) NExFunc.add (pairNatIota a b)

private def nExCVal (M : NExSort → Type u) [nExLang.MSStructure M] : M .iota :=
  MSStructure.funMap (L := nExLang) NExFunc.c (fun i : Fin 0 ↦ i.elim0)

private def nExRelVal (M : NExSort → Type u) [nExLang.MSStructure M]
    (a : M .nat) (b : M .iota) : Prop :=
  pairNatIota a b ∈ MSStructure.relMap (L := nExLang) NExRel.tri

@[simp] private lemma realize_nExZero {α : NExSort → Type z₁} {M : NExSort → Type u}
    [nExLang.MSStructure M] (v : ∀ s, α s → M s) :
    (nExZero (α := α)).realize v = nExZeroVal M :=
  nExNatLang.realize_zeroTerm v

@[simp] private lemma realize_nExSucc {α : NExSort → Type z₁} {M : NExSort → Type u}
    [nExLang.MSStructure M] (v : ∀ s, α s → M s) (t : nExLang.MSTerm α .nat) :
    (nExSucc t).realize v = nExSuccVal M (t.realize v) :=
  nExNatLang.realize_succTerm v t

@[simp] private lemma realize_nExAdd {α : NExSort → Type z₁} {M : NExSort → Type u}
    [nExLang.MSStructure M] (v : ∀ s, α s → M s)
    (t₁ : nExLang.MSTerm α .nat) (t₂ : nExLang.MSTerm α .iota) :
    (nExAdd t₁ t₂).realize v = nExAddVal M (t₁.realize v) (t₂.realize v) := by
  simp only [nExAdd, nExAddVal, MSTerm.realize_func]
  congr 1; funext i; fin_cases i <;> rfl

@[simp] private lemma realize_nExC {α : NExSort → Type z₁} {M : NExSort → Type u}
    [nExLang.MSStructure M] (v : ∀ s, α s → M s) :
    (nExC (α := α)).realize v = nExCVal M := by
  simp only [nExC, nExCVal, MSTerm.realize_func]
  congr 1; funext i; exact i.elim0

/-- `nExNatLang` satisfies the admissibility conditions of Section 5. -/
theorem isNLanguage_nExNatLang : IsNLanguage nExNatLang where
  exists_other_sort := ⟨.iota, by decide⟩
  no_arity_ge_two {n σ} hn := ⟨fun f ↦ by cases f <;> omega⟩
  arity_zero_eq {σ} f := by cases f; exact ⟨rfl, rfl⟩
  arity_one_eq {σ} f := by cases f; exact ⟨rfl, rfl⟩

private def nxX0 : nExLang.MSTerm (fun r ↦ Empty ⊕ BVar [.nat, .iota] r) .nat :=
  .var (.inr .zero)

private def nxY1 : nExLang.MSTerm (fun r ↦ Empty ⊕ BVar [.nat, .iota] r) .iota :=
  .var (.inr (.succ .zero))

/-- Two-sorted `n`-clause set `S(η)` consisting of `(C1)`–`(C3)` (`paper.tex` lines 829–833):
- `(C1)`: `0 ▷ c`
- `(C2)`: `∀ x y, x ▷ y → s(x) ▷ s(x) + y`
- `(C3)`: `∀ x y, η = x → ¬(x ▷ y)` -/
def nClauseSetS : NClauseSet nExNatLang :=
  [ ⟨[], [], [.posRel NExRel.tri (pairNatIota nExZero nExC)]⟩,
    ⟨[.nat, .iota], [],
      [.negRel NExRel.tri (pairNatIota nxX0 nxY1),
       .posRel NExRel.tri (pairNatIota (nExSucc nxX0) (nExAdd (nExSucc nxX0) nxY1))]⟩,
    ⟨[.nat, .iota], [nxX0], [.negRel NExRel.tri (pairNatIota nxX0 nxY1)]⟩ ]

private lemma realize_nBodyLit_posTri {M : NExSort → Type u} [nExLang.MSStructure M]
    {Δ : List NExSort} (a : M .nat) (xs : ∀ ⦃s⦄, BVar Δ s → M s)
    (t₁ : nExLang.MSTerm (fun r ↦ Empty ⊕ BVar Δ r) .nat)
    (t₂ : nExLang.MSTerm (fun r ↦ Empty ⊕ BVar Δ r) .iota) :
    (NBodyLit.posRel (N := nExNatLang) NExRel.tri (pairNatIota t₁ t₂)).toLiteral.toFormula.Realize
        (paramVal (nat := NExSort.nat) a) xs ↔
      nExRelVal M (t₁.realize (fun r ↦ Sum.elim Empty.elim (@xs r)))
        (t₂.realize (fun r ↦ Sum.elim Empty.elim (@xs r))) := by
  simp only [NBodyLit.toLiteral, Literal.toFormula_posRel, MSBoundedFormula.realize_rel,
    nExRelVal]
  refine iff_of_eq (congrArg (· ∈ MSStructure.relMap (L := nExLang) NExRel.tri) ?_)
  funext i; fin_cases i <;> exact realize_relabel_emptyElim (N := nExNatLang) a xs _

private lemma realize_nBodyLit_negTri {M : NExSort → Type u} [nExLang.MSStructure M]
    {Δ : List NExSort} (a : M .nat) (xs : ∀ ⦃s⦄, BVar Δ s → M s)
    (t₁ : nExLang.MSTerm (fun r ↦ Empty ⊕ BVar Δ r) .nat)
    (t₂ : nExLang.MSTerm (fun r ↦ Empty ⊕ BVar Δ r) .iota) :
    (NBodyLit.negRel (N := nExNatLang) NExRel.tri (pairNatIota t₁ t₂)).toLiteral.toFormula.Realize
        (paramVal (nat := NExSort.nat) a) xs ↔
      ¬ nExRelVal M (t₁.realize (fun r ↦ Sum.elim Empty.elim (@xs r)))
        (t₂.realize (fun r ↦ Sum.elim Empty.elim (@xs r))) := by
  simp only [NBodyLit.toLiteral, Literal.toFormula_negRel, MSBoundedFormula.realize_not,
    MSBoundedFormula.realize_rel, nExRelVal]
  refine not_congr (iff_of_eq (congrArg (· ∈ MSStructure.relMap (L := nExLang) NExRel.tri) ?_))
  funext i; fin_cases i <;> exact realize_relabel_emptyElim (N := nExNatLang) a xs _

private lemma realize_nClauseSetS {M : NExSort → Type u} [nExLang.MSStructure M] (a : M .nat) :
    nClauseSetS.toClauseSet.toFormula.Realize (paramVal (nat := NExSort.nat) a) ↔
      nExRelVal M (nExZeroVal M) (nExCVal M) ∧
      (∀ (x : M .nat) (y : M .iota), nExRelVal M x y →
        nExRelVal M (nExSuccVal M x) (nExAddVal M (nExSuccVal M x) y)) ∧
      (∀ (x : M .nat) (y : M .iota), a = x → ¬ nExRelVal M x y) := by
  rw [NClauseSet.realize_toClauseSet]
  simp only [nClauseSetS, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    NClause.realize_toClause, false_and, exists_false, false_or, exists_eq_left,
    exists_eq_or_imp, realize_nBodyLit_posTri, realize_nBodyLit_negTri, realize_nExZero,
    realize_nExC, realize_nExSucc, realize_nExAdd, nxX0, nxY1, MSTerm.realize_var, Sum.elim_inr]
  constructor
  · rintro ⟨hc1, hc2, hc3⟩
    refine ⟨hc1 BVar.elimNil, fun x y hxy ↦ ?_, fun x y hax hxy ↦ ?_⟩
    · rcases hc2 (BVar.cons x (BVar.cons y BVar.elimNil)) with hNot | hPos
      · exact absurd hxy hNot
      · exact hPos
    · rcases hc3 (BVar.cons x (BVar.cons y BVar.elimNil)) with hne | hNot
      · exact hne hax
      · exact hNot hxy
  · rintro ⟨hc1, hc2, hc3⟩
    refine ⟨fun _ ↦ hc1, fun xs ↦ ?_, fun xs ↦ ?_⟩
    · by_cases hxy : nExRelVal M (xs .zero) (xs (.succ .zero))
      · exact Or.inr (hc2 _ _ hxy)
      · exact Or.inl hxy
    · by_cases hax : a = xs .zero
      · exact Or.inr (hc3 _ _ hax)
      · exact Or.inl hax

private lemma realize_nClauseSetS_down_one {M : NExSort → Type u} [nExLang.MSStructure M]
    (a : M .nat) :
    (nClauseSetS.down 1).toClauseSet.toFormula.Realize (paramVal (nat := NExSort.nat) a) ↔
      nExRelVal M (nExZeroVal M) (nExCVal M) ∧
      (∀ (x : M .nat) (y : M .iota), nExRelVal M x y →
        nExRelVal M (nExSuccVal M x) (nExAddVal M (nExSuccVal M x) y)) ∧
      (∀ (x : M .nat) (y : M .iota), a = nExSuccVal M x → ¬ nExRelVal M x y) := by
  rw [NClauseSet.realize_down]
  simp only [nClauseSetS, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    false_and, exists_false, false_or, exists_eq_left, exists_eq_or_imp,
    realize_nBodyLit_posTri, realize_nBodyLit_negTri, realize_nExZero, realize_nExC,
    realize_nExSucc, realize_nExAdd, nxX0, nxY1, MSTerm.realize_var, Sum.elim_inr,
    Function.iterate_one]
  constructor
  · rintro ⟨hc1, hc2, hc3⟩
    refine ⟨hc1 BVar.elimNil, fun x y hxy ↦ ?_, fun x y hax hxy ↦ ?_⟩
    · rcases hc2 (BVar.cons x (BVar.cons y BVar.elimNil)) with hNot | hPos
      · exact absurd hxy hNot
      · exact hPos
    · rcases hc3 (BVar.cons x (BVar.cons y BVar.elimNil)) with hne | hNot
      · exact hne hax
      · exact hNot hxy
  · rintro ⟨hc1, hc2, hc3⟩
    refine ⟨fun _ ↦ hc1, fun xs ↦ ?_, fun xs ↦ ?_⟩
    · by_cases hxy : nExRelVal M (xs .zero) (xs (.succ .zero))
      · exact Or.inr (hc2 _ _ hxy)
      · exact Or.inl hxy
    · by_cases hax : a = nExSuccVal M (xs .zero)
      · exact Or.inr (hc3 _ _ hax)
      · exact Or.inl hax

/-- **Lemma 5.6**: the two-sorted `n`-clause set `S(η)` is refuted by an
`n`-clause cycle with `i = 0` and `j = 1`. -/
theorem s_refuted_by_nCycle : RefutedByNCycle nClauseSetS := by
  have _ : Nonempty NExSort := ⟨.nat⟩
  refine ⟨0, 1, nClauseSetS, ⟨le_rfl, fun _ h ↦ h, ?_, ?_⟩, fun k hk ↦ nomatch hk⟩
  · intro k _ hk
    have hk0 : k = 0 := Nat.lt_one_iff.mp hk
    subst hk0
    rw [msProves_iff_modelsNonempty, modelsNonempty_iff]
    intro M _ _ _ v xs
    have hv : v = fun _ ↦ Empty.elim := funext fun _ ↦ funext fun e ↦ Empty.elim e
    rw [BVar.eq_elimNil xs, hv]
    simp only [MSBoundedFormula.realize_all, MSBoundedFormula.realize_imp,
      ClauseSet.realize_toOpenNatFormula, MSBoundedFormula.realize_not,
      MSBoundedFormula.realize_equal, MSTerm.realize_var, Sum.elim_inr, BVar.cons_zero,
      NatSortLanguage.realize_numeral, Function.iterate_zero_apply, realize_nClauseSetS]
    rintro a ⟨hc1, _, hc3⟩ ha0
    exact hc3 (nExZeroVal M) (nExCVal M) ha0 hc1
  · rw [msProves_iff_modelsNonempty, modelsNonempty_iff]
    intro M _ _ _ v xs
    have hv : v = fun _ ↦ Empty.elim := funext fun _ ↦ funext fun e ↦ Empty.elim e
    rw [BVar.eq_elimNil xs, hv]
    simp only [MSBoundedFormula.realize_all, MSBoundedFormula.realize_imp,
      ClauseSet.realize_toOpenNatFormula, realize_nClauseSetS, realize_nClauseSetS_down_one]
    rintro a ⟨hc1, hc2, hc3⟩
    refine ⟨hc1, hc2, fun x y hax hxy ↦ ?_⟩
    exact hc3 (nExSuccVal M x) (nExAddVal M (nExSuccVal M x) y) hax (hc2 x y hxy)

private def collapseBVar :
    ∀ {Γ : List NExSort} {s : NExSort}, BVar Γ s → BVar (Γ.map fun _ ↦ ()) ()
  | _ :: _, _, .zero => .zero
  | _ :: _, _, .succ v => .succ (collapseBVar v)

private def uncollapseBVarVal {M : Unit → Type u} :
    ∀ {Γ : List NExSort}, (∀ ⦃s : NExSort⦄, BVar Γ s → M ()) →
      ∀ ⦃r : Unit⦄, BVar (Γ.map fun _ ↦ ()) r → M r
  | [], _, _, v => nomatch v
  | _ :: _, ys, _, .zero => ys .zero
  | _ :: _, ys, _, .succ v => uncollapseBVarVal (fun ⦃_⦄ u ↦ ys u.succ) v

private lemma uncollapseBVarVal_collapseBVar {M : Unit → Type u} :
    ∀ {Γ : List NExSort} (ys : ∀ ⦃s : NExSort⦄, BVar Γ s → M ())
      {s : NExSort} (v : BVar Γ s),
      uncollapseBVarVal ys (collapseBVar v) = ys v
  | _ :: _, _, _, .zero => rfl
  | _ :: _, ys, _, .succ v => uncollapseBVarVal_collapseBVar (fun ⦃_⦄ u ↦ ys u.succ) v

private lemma uncollapseBVarVal_cons {M : Unit → Type u} {s₀ : NExSort} {Γ : List NExSort}
    (a : M ()) (ys : ∀ ⦃s : NExSort⦄, BVar Γ s → M ()) :
    uncollapseBVarVal (Γ := s₀ :: Γ) (BVar.cons (s₀ := s₀) a ys) =
      BVar.cons (s₀ := ()) a (uncollapseBVarVal ys) := by
  funext r v
  cases v with
  | zero => rfl
  | succ v' => rfl

private def collapseTerm {Γ : List NExSort} {s : NExSort} :
    nExLang.MSTerm (fun r ↦ Empty ⊕ BVar Γ r) s →
      LTriPrime.MSTerm (fun r ↦ Empty ⊕ BVar (Γ.map fun _ ↦ ()) r) ()
  | .var (.inl e) => e.elim
  | .var (.inr v) => .var (.inr (collapseBVar v))
  | .func NExFunc.zero _ => triPrimeZero
  | .func NExFunc.succ ts => triPrimeSucc (collapseTerm (ts 0))
  | .func NExFunc.add ts => triPrimeAdd (collapseTerm (ts 0)) (collapseTerm (ts 1))
  | .func NExFunc.c _ => triPrimeZero

private def collapseFormula :
    ∀ {Γ : List NExSort}, nExLang.MSBoundedFormula (fun _ ↦ Empty) Γ →
      LTriPrime.MSBoundedFormula (fun _ ↦ Empty) (Γ.map fun _ ↦ ())
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (collapseTerm t₁) (collapseTerm t₂)
  | _, .rel NExRel.tri ts => triPrimeRel (collapseTerm (ts 0)) (collapseTerm (ts 1))
  | _, .imp φ₁ φ₂ => (collapseFormula φ₁).imp (collapseFormula φ₂)
  | _, .all _ θ => (collapseFormula θ).all ()

private lemma isQF_collapseFormula :
    ∀ {Γ : List NExSort} (φ : nExLang.MSBoundedFormula (fun _ ↦ Empty) Γ),
      φ.IsQF → (collapseFormula φ).IsQF
  | _, .falsum, _ => rfl
  | _, .equal _ _, _ => (MSBoundedFormula.isAtomic_equal _ _).isQF
  | _, .rel .tri _, _ => isQF_triPrimeRel _ _
  | _, .imp φ₁ φ₂, h => by
    simp only [collapseFormula, MSBoundedFormula.isQF_iff, MSBoundedFormula.isQFBool_imp,
      Bool.and_eq_true] at h ⊢
    exact ⟨isQF_collapseFormula φ₁ h.1, isQF_collapseFormula φ₂ h.2⟩
  | _, .all _ _, h => absurd h (MSBoundedFormula.not_all_isQF _ _)

section CollapseModel

private abbrev LiftM (M : Unit → Type u) (_ : NExSort) : Type u := M ()

@[instance_reducible]
private def liftTriPrimeStruct (M : Unit → Type u) [LTriPrime.MSStructure M] :
    nExLang.MSStructure (LiftM M) where
  funMap {_ _ _} f args := match f with
    | .zero => triPrimeZeroVal M
    | .succ => triPrimeSuccVal M (args 0)
    | .add => triPrimeAddVal M (args 0) (args 1)
    | .c => triPrimeZeroVal M
  relMap {_ _} R := match R with
    | .tri => {args | triPrimeRelVal M (args 0) (args 1)}

private local instance instLiftTriPrimeStruct (M : Unit → Type u) [LTriPrime.MSStructure M] :
    nExLang.MSStructure (LiftM M) :=
  liftTriPrimeStruct M

private lemma liftTriPrimeStruct_vals (M : Unit → Type u) [LTriPrime.MSStructure M] :
    nExZeroVal (LiftM M) = triPrimeZeroVal M ∧
    (∀ a, nExSuccVal (LiftM M) a = triPrimeSuccVal M a) ∧
    (∀ a b, nExAddVal (LiftM M) a b = triPrimeAddVal M a b) ∧
    nExCVal (LiftM M) = triPrimeZeroVal M ∧
    (∀ a b, nExRelVal (LiftM M) a b ↔ triPrimeRelVal M a b) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [nExZeroVal, NatSortLanguage.zeroVal_def]; rfl
  · intro a; rw [nExSuccVal, NatSortLanguage.succVal_def]; rfl
  · intro a b; rfl
  · rfl
  · intro a b; exact Iff.rfl

private lemma realize_collapseTerm (M : Unit → Type u) [LTriPrime.MSStructure M]
    (Γ : List NExSort) (ys : ∀ ⦃r : NExSort⦄, BVar Γ r → LiftM M r) :
    ∀ {s : NExSort} (t : nExLang.MSTerm (fun r ↦ Empty ⊕ BVar Γ r) s),
      (collapseTerm t).realize (fun r ↦ Sum.elim Empty.elim (@uncollapseBVarVal M Γ ys r)) =
        t.realize (M := LiftM M) (fun r ↦ Sum.elim Empty.elim (@ys r)) := by
  intro _ t
  induction t with
  | var x =>
    rcases x with e | v
    · exact e.elim
    · exact uncollapseBVarVal_collapseBVar ys v
  | func f ts ih =>
    cases f with
    | zero =>
      simp only [collapseTerm, realize_triPrimeZero, MSTerm.realize_func]
      rfl
    | succ =>
      simp only [collapseTerm, realize_triPrimeSucc, MSTerm.realize_func]
      exact congrArg (triPrimeSuccVal M) (ih 0)
    | add =>
      simp only [collapseTerm, realize_triPrimeAdd, MSTerm.realize_func]
      exact congrArg₂ (triPrimeAddVal M) (ih 0) (ih 1)
    | c =>
      simp only [collapseTerm, realize_triPrimeZero, MSTerm.realize_func]
      rfl

private lemma realize_collapseFormula (M : Unit → Type u) [LTriPrime.MSStructure M] :
    ∀ {Γ : List NExSort} (φ : nExLang.MSBoundedFormula (fun _ ↦ Empty) Γ)
      (ys : ∀ ⦃r : NExSort⦄, BVar Γ r → LiftM M r),
      (collapseFormula φ).Realize (fun _ ↦ Empty.elim) (uncollapseBVarVal ys) ↔
        φ.Realize (M := LiftM M) (fun _ ↦ Empty.elim) ys
  | _, .falsum, _ => Iff.rfl
  | _, .equal t₁ t₂, ys => by
    simp only [collapseFormula, MSBoundedFormula.realize_equal, realize_collapseTerm]
  | _, .rel .tri ts, ys => by
    simp only [collapseFormula, realize_triPrimeRel, realize_collapseTerm,
      MSBoundedFormula.realize_rel]
    exact Iff.rfl
  | _, .imp φ₁ φ₂, ys => by
    simp only [collapseFormula, MSBoundedFormula.realize_imp,
      realize_collapseFormula M φ₁ ys, realize_collapseFormula M φ₂ ys]
  | _, .all s₀ θ, ys => by
    simp only [collapseFormula, MSBoundedFormula.realize_all]
    refine forall_congr' fun a ↦ ?_
    rw [← uncollapseBVarVal_cons a ys]
    exact realize_collapseFormula M θ (BVar.cons a ys)

private lemma liftTriPrimeStruct_models_iOpen (M : Unit → Type u) [LTriPrime.MSStructure M]
    (hM : M ⊨ theoryIOpen triPrimeNatLang) :
    LiftM M ⊨ theoryIOpen nExNatLang := by
  obtain ⟨h0Eq, hsEq, _, _, _⟩ := liftTriPrimeStruct_vals M
  intro σ hσ
  obtain ⟨Δ, ψ, hqf, rfl⟩ := (mem_theoryIOpen_iff nExNatLang σ).mp hσ
  have hInd := (realize_indAxiom triPrimeNatLang (Δ.map fun _ ↦ ()) (collapseFormula ψ)).mp
    (hM _ ((mem_theoryIOpen_iff triPrimeNatLang _).mpr ⟨_, _, isQF_collapseFormula ψ hqf, rfl⟩))
  rw [realize_indAxiom]
  intro zs hBase hStep x
  have hBase' : (collapseFormula ψ).Realize (fun _ ↦ Empty.elim)
      (BVar.cons triPrimeNatLang.zeroVal (uncollapseBVarVal zs)) := by
    have hz : triPrimeNatLang.zeroVal (M := M) = nExNatLang.zeroVal (M := LiftM M) := by
      rw [← triPrimeZeroVal_def, ← h0Eq]; rfl
    rw [hz, ← uncollapseBVarVal_cons (M := M) (s₀ := .nat)
      (nExNatLang.zeroVal (M := LiftM M)) zs, realize_collapseFormula]
    exact hBase
  have hStep' : ∀ y : M (),
      (collapseFormula ψ).Realize (fun _ ↦ Empty.elim)
        (BVar.cons y (uncollapseBVarVal zs)) →
      (collapseFormula ψ).Realize (fun _ ↦ Empty.elim)
        (BVar.cons (triPrimeNatLang.succVal y) (uncollapseBVarVal zs)) := by
    intro y hy
    have hs : triPrimeNatLang.succVal y = nExNatLang.succVal (M := LiftM M) y := by
      rw [← triPrimeSuccVal_def, ← hsEq]; rfl
    rw [hs, ← uncollapseBVarVal_cons (M := M) (s₀ := .nat)
      (nExNatLang.succVal (M := LiftM M) y) zs, realize_collapseFormula]
    rw [← uncollapseBVarVal_cons (M := M) (s₀ := .nat) y zs, realize_collapseFormula] at hy
    exact hStep y hy
  have hAll := hInd (uncollapseBVarVal zs) hBase' hStep' x
  rw [← uncollapseBVarVal_cons (M := M) (s₀ := .nat) x zs, realize_collapseFormula] at hAll
  exact hAll

/-- **Proposition 5.7**: `IOpen(L) ⊬ ¬S(η)`. -/
theorem nClauseSetS_not_provable_in_iOpen :
    ¬ MSTheory.MSProves (theoryIOpen nExNatLang)
      ((∼nClauseSetS.toClauseSet.toOpenNatFormula).all .nat) := by
  intro hProves
  apply sTri_refutable_and_not_in_iOpen.2
  have _ : Nonempty Unit := ⟨()⟩
  have _ : Nonempty NExSort := ⟨.nat⟩
  have hModN := (msProves_iff_modelsNonempty (theoryIOpen nExNatLang) _).mp hProves
  rw [msProves_iff_modelsNonempty, modelsNonempty_iff]
  intro M _ _ hIOpen v xs
  have hv : v = fun _ ↦ Empty.elim := funext fun _ ↦ funext fun e ↦ Empty.elim e
  rw [BVar.eq_elimNil xs, hv]
  simp only [MSBoundedFormula.realize_all, MSBoundedFormula.realize_not,
    ClauseSet.realize_toOpenNatFormula]
  intro a hSTri
  have _ : ∀ s : NExSort, Nonempty (LiftM M s) := fun _ ↦ inferInstance
  have hLiftIOpen : LiftM M ⊨ theoryIOpen nExNatLang :=
    liftTriPrimeStruct_models_iOpen M hIOpen
  have hNotNS := (modelsNonempty_iff (theoryIOpen nExNatLang) _).mp hModN
    (LiftM M) hLiftIOpen (fun _ ↦ Empty.elim) BVar.elimNil
  simp only [MSBoundedFormula.realize_all, MSBoundedFormula.realize_not,
    ClauseSet.realize_toOpenNatFormula, realize_nClauseSetS] at hNotNS
  apply hNotNS a
  obtain ⟨_, _, h6, h7, hNot⟩ := (realize_clauseSetSTri a).mp hSTri
  obtain ⟨h0Eq, hsEq, hAddEq, hCEq, hRelEq⟩ := liftTriPrimeStruct_vals M
  refine ⟨?_, ?_, ?_⟩
  · rw [h0Eq, hCEq, hRelEq]; exact h6
  · intro x y hxy
    rw [hRelEq] at hxy ⊢
    rw [hsEq, hAddEq]
    exact h7 x y hxy
  · intro x y hax hxy
    rw [hRelEq] at hxy
    subst hax
    exact hNot y hxy

end CollapseModel

/-- **Corollary 5.8**: there exists an admissible language `L` and an
`L` `n`-clause set `S(η)` refuted by an `n`-clause cycle such that `IOpen(L) ⊬ ∀ x, ¬S(x)`. -/
theorem nClause_cycles_not_contained_in_open_induction :
    ∃ (S : Type) (_ : Finite S) (L : MSLanguage.{0, 0, 0} S) (N : NatSortLanguage S L)
      (R : NClauseSet N),
      IsNLanguage N ∧ RefutedByNCycle R ∧
        ¬ MSTheory.MSProves (theoryIOpen N) ((∼R.toClauseSet.toOpenNatFormula).all N.nat) :=
  ⟨NExSort, inferInstance, nExLang, nExNatLang, nClauseSetS,
    isNLanguage_nExNatLang, s_refuted_by_nCycle, nClauseSetS_not_provable_in_iOpen⟩

end NSeparation

end Papers.arxiv_1910_03917

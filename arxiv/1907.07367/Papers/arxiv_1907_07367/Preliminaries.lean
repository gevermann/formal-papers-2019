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

public import PaperLib.Computability.QueryComplexity.PromiseAdversary
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.SetLike.Fintype
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

import PaperLib.LinearAlgebra.Basis.SubspaceComplement
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.FieldTheory.Finiteness

/-!
# Preliminaries for Generalized Simon's Problem

This module formalizes the group-theoretic preliminaries, the promise problem
$\mathsf{GSP}(p, n, k)$ and its classical query solver predicates, the query-set difference-set
bounds, partial-assignment extension and exact counting lemmas, and the concrete $4$-bit binary
example for generalized Simon's problem (`arXiv:1907.07367v6`) under standard Lean axioms.

## Main definitions

- `Papers.arxiv_1907_07367.addSubgroupToSubmodule`,
  `Papers.arxiv_1907_07367.addSubgroupEquivSubmodule`, `Papers.arxiv_1907_07367.coset`,
  `Papers.arxiv_1907_07367.cosetFinset`: canonical order isomorphism between additive subgroups
  and $\mathbb{F}_p$-subspaces of $\mathbb{F}_p^n$, and affine cosets as sets and finsets.
- `Papers.arxiv_1907_07367.IsMinimalGenSet`, `Papers.arxiv_1907_07367.IsComplementSubgroup`:
  minimal generating sets and complement subgroups in a subgroup $G \le \mathbb{F}_p^n$.
- `Papers.arxiv_1907_07367.IsGSPFunction`, `Papers.arxiv_1907_07367.HasGSPPromise`,
  `Papers.arxiv_1907_07367.SolvesGSPDet`, `Papers.arxiv_1907_07367.SolvesGSPNonadaptive`,
  `Papers.arxiv_1907_07367.SolvesGSPRand`, `Papers.arxiv_1907_07367.diffSet`: the generalized
  Simon promise, deterministic, nonadaptive, and randomized query solver predicates on
  `QueryComplexity.DTree`, `PaperLib.QueryComplexity.NonadaptiveAlg`, and
  `PaperLib.QueryComplexity.FinRandDTree`, and pairwise query difference sets.
- `Papers.arxiv_1907_07367.example1Subgroup`, `Papers.arxiv_1907_07367.example1Func`,
  `Papers.arxiv_1907_07367.exhaustiveNonadaptiveAlg`: concrete $4$-bit binary example
  ($p = 2, n = 4, k = 2$) and an exhaustive nonadaptive solver.

## Main results

- `Papers.arxiv_1907_07367.card_submodule`, `Papers.arxiv_1907_07367.natCard_submodule`,
  `Papers.arxiv_1907_07367.card_cosetFinset`,
  `Papers.arxiv_1907_07367.isMinimalGenSet_iff_linearIndependent`,
  `Papers.arxiv_1907_07367.card_span_of_isMinimalGenSet`,
  `Papers.arxiv_1907_07367.exists_complementSubgroup`,
  `Papers.arxiv_1907_07367.fact_exgroup`, `Papers.arxiv_1907_07367.fact_linear`,
  `Papers.arxiv_1907_07367.fact_join`: subspace and coset cardinalities, equivalence of minimal
  generating sets with linear independence, existence of complement subgroups, disjoint-sum bases,
  linear-independence criterion, and coset-disjointness characterization.
- `Papers.arxiv_1907_07367.card_quotient_eq`,
  `Papers.arxiv_1907_07367.isGSPFunction_comp_mkQ`,
  `Papers.arxiv_1907_07367.exists_isGSPFunction_iff`,
  `Papers.arxiv_1907_07367.card_isGSPFunction_agree_on`,
  `Papers.arxiv_1907_07367.card_quotient_embedding_agree_on`,
  `Papers.arxiv_1907_07367.exists_isGSPFunction_of_eq_on`: uniqueness of the hidden subgroup,
  quotient cardinality $p^{n - \dim S}$, existence criterion $p^{n - k} \le |X|$, exact
  $S$-independent extension count, and partial-oracle extension.
- `Papers.arxiv_1907_07367.SolvesGSPDet.solvesGSPRand`,
  `Papers.arxiv_1907_07367.SolvesGSPNonadaptive.solvesGSPDet`,
  `Papers.arxiv_1907_07367.card_diffSet_le_sq`,
  `Papers.arxiv_1907_07367.card_diffSet_erase_zero_le`,
  `Papers.arxiv_1907_07367.finrank_span_diffSet_le`: solver reductions and difference-set
  cardinality and rank bounds.
- `Papers.arxiv_1907_07367.isGSPFunction_example1`,
  `Papers.arxiv_1907_07367.mem_example1Subgroup_iff`,
  `Papers.arxiv_1907_07367.example1Func_table`,
  `Papers.arxiv_1907_07367.solvesGSPNonadaptive_exhaustiveNonadaptiveAlg`: concrete witnesses
  establishing joint non-vacuity of the promise and all three solver predicates.

## Source correspondence

- `GSP_new.tex` (`arXiv:1907.07367v6`):
  - Example / Table  (`GSP_new.tex:140-162`):
    `Papers.arxiv_1907_07367.example1Subgroup`, `Papers.arxiv_1907_07367.example1Func`,
    `Papers.arxiv_1907_07367.mem_example1Subgroup_iff`,
    `Papers.arxiv_1907_07367.example1Func_table`,
    `Papers.arxiv_1907_07367.isGSPFunction_example1`.
  - Problem  (`GSP_new.tex:165-177`):
    `Papers.arxiv_1907_07367.IsGSPFunction`, `Papers.arxiv_1907_07367.HasGSPPromise`,
    `Papers.arxiv_1907_07367.SolvesGSPDet`,
    `Papers.arxiv_1907_07367.SolvesGSPNonadaptive`,
    `Papers.arxiv_1907_07367.SolvesGSPRand`.
  - Definition  (`GSP_new.tex:351-357`):
    `Papers.arxiv_1907_07367.IsComplementSubgroup`,
    `Papers.arxiv_1907_07367.isComplementSubgroup_def`,
    `Papers.arxiv_1907_07367.isComplementSubgroup_iff`,
    `Papers.arxiv_1907_07367.isComplementSubgroup_top_iff`,
    `Papers.arxiv_1907_07367.exists_complementSubgroup`.
  - Fact  (`GSP_new.tex:362-365`):
    `Papers.arxiv_1907_07367.fact_exgroup`.
  - Fact  (`GSP_new.tex:367-370`):
    `Papers.arxiv_1907_07367.fact_linear`.
  - Fact  (`GSP_new.tex:372-380`):
    `Papers.arxiv_1907_07367.fact_join`.
-/

public section

namespace Papers.arxiv_1907_07367

open PaperLib.QueryComplexity

section SubgroupsAndCosets

/-- Converts an additive subgroup of $\mathbb{F}_p^n$ into a $\mathbb{Z}/p\mathbb{Z}$-submodule
with the same carrier set, using the fact that scalar multiplication by $c \in \mathbb{F}_p$
coincides with repeated addition by `ZMod.val c`. -/
def addSubgroupToSubmodule {p n : ℕ} [Fact p.Prime] (H : AddSubgroup (Fin n → ZMod p)) :
    Submodule (ZMod p) (Fin n → ZMod p) where
  carrier := (H : Set (Fin n → ZMod p))
  add_mem' := H.add_mem
  zero_mem' := H.zero_mem
  smul_mem' c x hx := by
    have hsmul : c • x = c.val • x := by
      ext i
      simp only [Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, ZMod.natCast_zmod_val]
    rw [hsmul]
    exact H.nsmul_mem hx c.val

/-- Definitional equality for `Papers.arxiv_1907_07367.addSubgroupToSubmodule`. -/
lemma addSubgroupToSubmodule_def {p n : ℕ} [Fact p.Prime] (H : AddSubgroup (Fin n → ZMod p)) :
    (addSubgroupToSubmodule H : Set (Fin n → ZMod p)) = (H : Set (Fin n → ZMod p)) := by
  rfl

/-- Membership in `Papers.arxiv_1907_07367.addSubgroupToSubmodule` agrees with membership in the
underlying additive subgroup. -/
@[simp, grind =]
lemma mem_addSubgroupToSubmodule_iff {p n : ℕ} [Fact p.Prime]
    {H : AddSubgroup (Fin n → ZMod p)} {x : Fin n → ZMod p} :
    x ∈ addSubgroupToSubmodule H ↔ x ∈ H :=
  Iff.rfl

/-- Canonical order isomorphism between additive subgroups of $\mathbb{F}_p^n$ and
$\mathbb{Z}/p\mathbb{Z}$-submodules of $\mathbb{F}_p^n$, preserving carrier sets and all lattice
operations ($\le, \sqcup, \sqcap, \bot, \top$). -/
def addSubgroupEquivSubmodule (p n : ℕ) [Fact p.Prime] :
    AddSubgroup (Fin n → ZMod p) ≃o Submodule (ZMod p) (Fin n → ZMod p) where
  toFun := addSubgroupToSubmodule
  invFun V := V.toAddSubgroup
  left_inv H := by
    ext x
    rfl
  right_inv V := by
    ext x
    rfl
  map_rel_iff' := Iff.rfl

/-- Definitional equality for `Papers.arxiv_1907_07367.addSubgroupEquivSubmodule`. -/
lemma addSubgroupEquivSubmodule_def (p n : ℕ) [Fact p.Prime] (H : AddSubgroup (Fin n → ZMod p)) :
    addSubgroupEquivSubmodule p n H = addSubgroupToSubmodule H := by
  rfl

/-- Membership in `Papers.arxiv_1907_07367.addSubgroupEquivSubmodule` preserves the carrier
set. -/
@[simp, grind =]
lemma addSubgroupEquivSubmodule_apply (p n : ℕ) [Fact p.Prime]
    (H : AddSubgroup (Fin n → ZMod p)) (x : Fin n → ZMod p) :
    x ∈ addSubgroupEquivSubmodule p n H ↔ x ∈ H :=
  Iff.rfl

/-- The inverse of `Papers.arxiv_1907_07367.addSubgroupEquivSubmodule` is
`Submodule.toAddSubgroup`. -/
@[simp, grind =]
lemma addSubgroupEquivSubmodule_symm_apply (p n : ℕ) [Fact p.Prime]
    (V : Submodule (ZMod p) (Fin n → ZMod p)) :
    (addSubgroupEquivSubmodule p n).symm V = V.toAddSubgroup := by
  rfl

/-- Every $\mathbb{F}_p$-subspace $V \le \mathbb{F}_p^n$ has `Fintype.card` equal to
$p^{\dim_{\mathbb{F}_p} V}$ for any `Fintype ↥V` instance. -/
theorem card_submodule {p n : ℕ} [Fact p.Prime] (V : Submodule (ZMod p) (Fin n → ZMod p))
    [Fintype V] :
    Fintype.card V = p ^ Module.finrank (ZMod p) V := by
  simpa only [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod p) (V := V)

/-- Every $\mathbb{F}_p$-subspace $V \le \mathbb{F}_p^n$ has `Nat.card` equal to
$p^{\dim_{\mathbb{F}_p} V}$. -/
theorem natCard_submodule {p n : ℕ} [Fact p.Prime] (V : Submodule (ZMod p) (Fin n → ZMod p)) :
    Nat.card V = p ^ Module.finrank (ZMod p) V := by
  have _ : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card, card_submodule]

/-- The affine coset $V + w = \{v + w \mid v \in V\}$ of a subspace $V \le \mathbb{F}_p^n$
translated by $w \in \mathbb{F}_p^n$. -/
def coset {p n : ℕ} [Fact p.Prime] (V : Submodule (ZMod p) (Fin n → ZMod p))
    (w : Fin n → ZMod p) : Set (Fin n → ZMod p) :=
  {x | ∃ v ∈ V, x = v + w}

/-- Definitional equality for `Papers.arxiv_1907_07367.coset`. -/
lemma coset_def {p n : ℕ} [Fact p.Prime] (V : Submodule (ZMod p) (Fin n → ZMod p))
    (w : Fin n → ZMod p) :
    coset V w = {x | ∃ v ∈ V, x = v + w} := by
  rfl

/-- Membership characterization of the coset $V + w$: $x \in V + w \iff x - w \in V$. -/
@[simp, grind =]
lemma mem_coset_iff {p n : ℕ} [Fact p.Prime] {V : Submodule (ZMod p) (Fin n → ZMod p)}
    {w x : Fin n → ZMod p} :
    x ∈ coset V w ↔ x - w ∈ V := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    simpa only [add_sub_cancel_right] using hv
  · intro h
    exact ⟨x - w, h, (sub_add_cancel x w).symm⟩

/-- If $w \notin V$, then $0 \notin V + w$. -/
lemma zero_notMem_coset_of_notMem {p n : ℕ} [Fact p.Prime]
    {V : Submodule (ZMod p) (Fin n → ZMod p)} {w : Fin n → ZMod p} (hw : w ∉ V) :
    (0 : Fin n → ZMod p) ∉ coset V w := by
  rw [mem_coset_iff, zero_sub]
  intro hneg
  exact hw (by simpa only [neg_neg] using V.neg_mem hneg)

/-- Every coset $V + w$ is contained in the subspace $V \sqcup (\mathbb{F}_p \cdot w)$. -/
lemma coset_subset_sup_span {p n : ℕ} [Fact p.Prime]
    (V : Submodule (ZMod p) (Fin n → ZMod p)) (w : Fin n → ZMod p) :
    coset V w ⊆ ((V ⊔ (ZMod p ∙ w) : Submodule (ZMod p) (Fin n → ZMod p)) :
      Set (Fin n → ZMod p)) := by
  rintro x ⟨v, hv, rfl⟩
  exact Submodule.add_mem_sup hv (Submodule.mem_span_singleton_self w)

/-- Finite set of elements of the coset $V + w$ in $\mathbb{F}_p^n$. -/
noncomputable def cosetFinset {p n : ℕ} [Fact p.Prime]
    (V : Submodule (ZMod p) (Fin n → ZMod p)) (w : Fin n → ZMod p) :
    Finset (Fin n → ZMod p) := by
  classical
  exact Finset.univ.filter (fun x ↦ x ∈ coset V w)

/-- Definitional equality for `Papers.arxiv_1907_07367.cosetFinset`. -/
lemma cosetFinset_def {p n : ℕ} [Fact p.Prime]
    (V : Submodule (ZMod p) (Fin n → ZMod p)) (w : Fin n → ZMod p) :
    cosetFinset V w = by classical exact Finset.univ.filter (fun x ↦ x ∈ coset V w) := by
  rfl

/-- Membership in `Papers.arxiv_1907_07367.cosetFinset` coincides with membership in
`Papers.arxiv_1907_07367.coset`. -/
@[simp, grind =]
lemma mem_cosetFinset_iff {p n : ℕ} [Fact p.Prime]
    {V : Submodule (ZMod p) (Fin n → ZMod p)} {w x : Fin n → ZMod p} :
    x ∈ cosetFinset V w ↔ x - w ∈ V := by
  classical
  rw [cosetFinset_def]
  simp

/-- The finite coset `Papers.arxiv_1907_07367.cosetFinset` of $V$ translated by $w$ has
cardinality $p^{\dim_{\mathbb{F}_p} V}$. -/
theorem card_cosetFinset {p n : ℕ} [Fact p.Prime]
    (V : Submodule (ZMod p) (Fin n → ZMod p)) (w : Fin n → ZMod p) :
    (cosetFinset V w).card = p ^ Module.finrank (ZMod p) V := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  rw [← card_submodule V]
  symm
  refine Finset.card_bij (fun (v : V) _ ↦ (v : Fin n → ZMod p) + w) ?_ ?_ ?_
  · intro v _
    rw [mem_cosetFinset_iff, add_sub_cancel_right]
    exact v.2
  · intro v₁ _ v₂ _ heq
    exact Subtype.ext (add_right_cancel heq)
  · intro x hx
    rw [mem_cosetFinset_iff] at hx
    exact ⟨⟨x - w, hx⟩, Finset.mem_univ _, sub_add_cancel x w⟩

end SubgroupsAndCosets

section MinimalGenSetAndFacts

variable {p n : ℕ} [Fact p.Prime]

/-- A finite subset $X \subseteq \mathbb{F}_p^n$ is a minimal generating set (linearly independent
in the sense of generating sets) if no proper subset $Y \subsetneq X$ spans the same subspace as
$X$. -/
@[expose] def IsMinimalGenSet (X : Finset (Fin n → ZMod p)) : Prop :=
  ∀ Y ⊂ X, Submodule.span (ZMod p) (Y : Set (Fin n → ZMod p)) ≠
    Submodule.span (ZMod p) (X : Set (Fin n → ZMod p))

/-- Definitional equality for `Papers.arxiv_1907_07367.IsMinimalGenSet`. -/
lemma isMinimalGenSet_def (X : Finset (Fin n → ZMod p)) :
    IsMinimalGenSet X =
      ∀ Y ⊂ X, Submodule.span (ZMod p) (Y : Set (Fin n → ZMod p)) ≠
        Submodule.span (ZMod p) (X : Set (Fin n → ZMod p)) :=
  rfl

/-- Unfolding characterization of `Papers.arxiv_1907_07367.IsMinimalGenSet`. -/
lemma isMinimalGenSet_iff {X : Finset (Fin n → ZMod p)} :
    IsMinimalGenSet X ↔
      ∀ Y ⊂ X, Submodule.span (ZMod p) (Y : Set (Fin n → ZMod p)) ≠
        Submodule.span (ZMod p) (X : Set (Fin n → ZMod p)) :=
  Iff.rfl

/-- A finite subset $X \subseteq \mathbb{F}_p^n$ is a minimal generating set if and only if its
inclusion `Subtype.val : X → (Fin n → ZMod p)` is $\mathbb{F}_p$-linearly independent. -/
theorem isMinimalGenSet_iff_linearIndependent {X : Finset (Fin n → ZMod p)} :
    IsMinimalGenSet X ↔ LinearIndependent (ZMod p) (fun x : X ↦ (x : Fin n → ZMod p)) := by
  classical
  constructor
  · intro hmin
    rw [linearIndependent_iff_notMem_span]
    intro x hx
    have hssub : X.erase x.1 ⊂ X := Finset.erase_ssubset x.2
    apply hmin (X.erase x.1) hssub
    apply le_antisymm
    · exact Submodule.span_mono (Finset.coe_subset.mpr (Finset.erase_subset x.1 X))
    · rw [Submodule.span_le]
      intro y hy
      rw [Finset.mem_coe] at hy
      by_cases hyx : y = x.1
      · subst hyx
        have hrange :
            ((fun a : X ↦ (a : Fin n → ZMod p)) '' (Set.univ \ {x})) =
              ((X.erase x.1 : Finset (Fin n → ZMod p)) : Set (Fin n → ZMod p)) := by
          ext z
          simp only [Set.mem_image, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and,
            Finset.mem_coe, Finset.mem_erase]
          constructor
          · rintro ⟨⟨z, hz⟩, hne, rfl⟩
            exact ⟨fun h ↦ hne (Subtype.ext h), hz⟩
          · rintro ⟨hne, hz⟩
            exact ⟨⟨z, hz⟩, fun h ↦ hne (congrArg Subtype.val h), rfl⟩
        rw [hrange] at hx
        exact hx
      · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hyx, hy⟩))
  · intro hli Y hYX hspan
    obtain ⟨x, hxX, hxY⟩ := Finset.exists_of_ssubset hYX
    have hx_in : x ∈ Submodule.span (ZMod p) (Y : Set (Fin n → ZMod p)) := by
      rw [hspan]
      exact Submodule.subset_span (Finset.mem_coe.mpr hxX)
    have hYsub : (Y : Set (Fin n → ZMod p)) ⊆
        (fun a : X ↦ (a : Fin n → ZMod p)) '' (Set.univ \ {⟨x, hxX⟩}) := by
      intro z hz
      rw [Finset.mem_coe] at hz
      have hzX : z ∈ X := hYX.1 hz
      refine ⟨⟨z, hzX⟩, ?_, rfl⟩
      simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and]
      intro heq
      have hzx : z = x := congrArg Subtype.val heq
      exact hxY (hzx ▸ hz)
    have hx_mem :
        (⟨x, hxX⟩ : X).1 ∈ Submodule.span (ZMod p)
          ((fun a : X ↦ (a : Fin n → ZMod p)) '' (Set.univ \ {⟨x, hxX⟩})) :=
      Submodule.span_mono hYsub hx_in
    exact (linearIndependent_iff_notMem_span.mp hli) ⟨x, hxX⟩ hx_mem

/-- The $\mathbb{F}_p$-span of a minimal generating set $X \subseteq \mathbb{F}_p^n$ has
dimension $|X|$. -/
theorem finrank_span_of_isMinimalGenSet {X : Finset (Fin n → ZMod p)}
    (hX : IsMinimalGenSet X) :
    Module.finrank (ZMod p) (Submodule.span (ZMod p) (X : Set (Fin n → ZMod p))) = X.card := by
  have hli := isMinimalGenSet_iff_linearIndependent.mp hX
  have hrange : Set.range (fun x : X ↦ (x : Fin n → ZMod p)) = (X : Set (Fin n → ZMod p)) := by
    ext z
    simp
  rw [← hrange, finrank_span_eq_card hli, Fintype.card_coe]

/-- The $\mathbb{F}_p$-span of a minimal generating set $X \subseteq \mathbb{F}_p^n$ has
cardinality $p^{|X|}$. -/
theorem card_span_of_isMinimalGenSet {X : Finset (Fin n → ZMod p)}
    (hX : IsMinimalGenSet X) :
    Nat.card (Submodule.span (ZMod p) (X : Set (Fin n → ZMod p))) = p ^ X.card := by
  rw [natCard_submodule, finrank_span_of_isMinimalGenSet hX]

/-- A subgroup $\overline{H}_G \le \mathbb{F}_p^n$ is a complement subgroup of $H$ in $G$ if
$H \sqcup \overline{H}_G = G$ and $H \sqcap \overline{H}_G = \bot$. -/
@[expose] def IsComplementSubgroup (G H Hbar : Submodule (ZMod p) (Fin n → ZMod p)) : Prop :=
  H ⊔ Hbar = G ∧ H ⊓ Hbar = ⊥

/-- Definitional equality for `Papers.arxiv_1907_07367.IsComplementSubgroup`. -/
lemma isComplementSubgroup_def (G H Hbar : Submodule (ZMod p) (Fin n → ZMod p)) :
    IsComplementSubgroup G H Hbar = (H ⊔ Hbar = G ∧ H ⊓ Hbar = ⊥) :=
  rfl

/-- Unfolding characterization of `Papers.arxiv_1907_07367.IsComplementSubgroup`. -/
lemma isComplementSubgroup_iff {G H Hbar : Submodule (ZMod p) (Fin n → ZMod p)} :
    IsComplementSubgroup G H Hbar ↔ H ⊔ Hbar = G ∧ H ⊓ Hbar = ⊥ :=
  Iff.rfl

/-- A complement subgroup of $H$ in the full space $\top = \mathbb{F}_p^n$ is precisely a lattice
complement `IsCompl H Hbar`. -/
theorem isComplementSubgroup_top_iff {H Hbar : Submodule (ZMod p) (Fin n → ZMod p)} :
    IsComplementSubgroup ⊤ H Hbar ↔ IsCompl H Hbar := by
  rw [isComplementSubgroup_iff, isCompl_iff, codisjoint_iff, disjoint_iff, and_comm]

/-- Every subgroup $H \le G$ of a subgroup $G \le \mathbb{F}_p^n$ admits a complement subgroup
$\overline{H}_G$ in $G$. -/
theorem exists_complementSubgroup {G H : Submodule (ZMod p) (Fin n → ZMod p)} (hHG : H ≤ G) :
    ∃ Hbar, IsComplementSubgroup G H Hbar := by
  let H' : Submodule (ZMod p) G := H.comap G.subtype
  obtain ⟨K', hK'⟩ := Submodule.exists_isCompl H'
  refine ⟨K'.map G.subtype, ?_, ?_⟩
  · have hHmap : H'.map G.subtype = H := by
      rw [Submodule.map_comap_eq_of_le (by simpa only [Submodule.range_subtype] using hHG)]
    rw [← hHmap, ← Submodule.map_sup, hK'.sup_eq_top, Submodule.map_top, Submodule.range_subtype]
  · have hHmap : H'.map G.subtype = H := by
      rw [Submodule.map_comap_eq_of_le (by simpa only [Submodule.range_subtype] using hHG)]
    rw [← hHmap, ← Submodule.map_inf _ G.injective_subtype, hK'.inf_eq_bot, Submodule.map_bot]

/-- If $V, W \le \mathbb{F}_p^n$ satisfy $V \sqcap W = \bot$ and $X, Y$ are minimal generating
sets of $V$ and $W$ respectively, then $\dim(V \sqcup W) = \dim V + \dim W$, $X \cup Y$ is a
minimal generating set, and $\mathrm{span}(X \cup Y) = V \sqcup W$. -/
theorem fact_exgroup {V W : Submodule (ZMod p) (Fin n → ZMod p)}
    (hVW : V ⊓ W = ⊥) {X Y : Finset (Fin n → ZMod p)}
    (hX : IsMinimalGenSet X) (hXV : Submodule.span (ZMod p) (X : Set (Fin n → ZMod p)) = V)
    (hY : IsMinimalGenSet Y) (hYW : Submodule.span (ZMod p) (Y : Set (Fin n → ZMod p)) = W) :
    Module.finrank (ZMod p) ↥(V ⊔ W) =
        Module.finrank (ZMod p) V + Module.finrank (ZMod p) W ∧
      IsMinimalGenSet (X ∪ Y) ∧
      Submodule.span (ZMod p) ((X ∪ Y : Finset (Fin n → ZMod p)) : Set (Fin n → ZMod p)) =
        V ⊔ W := by
  classical
  have hspan_union :
      Submodule.span (ZMod p) ((X ∪ Y : Finset (Fin n → ZMod p)) : Set (Fin n → ZMod p)) =
        V ⊔ W := by
    rw [Finset.coe_union, Submodule.span_union, hXV, hYW]
  have hfinrank :
      Module.finrank (ZMod p) ↥(V ⊔ W) =
        Module.finrank (ZMod p) V + Module.finrank (ZMod p) W := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq V W
    rw [hVW, finrank_bot, add_zero] at h
    exact h
  have hdisjXY : Disjoint X Y := by
    rw [Finset.disjoint_left]
    intro a haX haY
    have haV : a ∈ V := hXV ▸ Submodule.subset_span (Finset.mem_coe.mpr haX)
    have haW : a ∈ W := hYW ▸ Submodule.subset_span (Finset.mem_coe.mpr haY)
    have ha0 : a = 0 := by
      have hmem : a ∈ V ⊓ W := ⟨haV, haW⟩
      rw [hVW] at hmem
      exact (Submodule.mem_bot (ZMod p)).mp hmem
    have hliX := isMinimalGenSet_iff_linearIndependent.mp hX
    exact hliX.ne_zero ⟨a, haX⟩ ha0
  have hliX := isMinimalGenSet_iff_linearIndependent.mp hX
  have hliY := isMinimalGenSet_iff_linearIndependent.mp hY
  have hdisj : Disjoint V W := disjoint_iff.mpr hVW
  let e : (X ⊕ Y) ≃ (X ∪ Y : Finset (Fin n → ZMod p)) :=
    { toFun := fun s ↦ match s with
        | Sum.inl x => ⟨x.1, Finset.mem_union_left Y x.2⟩
        | Sum.inr y => ⟨y.1, Finset.mem_union_right X y.2⟩
      invFun := fun z ↦
        if hz : z.1 ∈ X then Sum.inl ⟨z.1, hz⟩
        else Sum.inr ⟨z.1, (Finset.mem_union.mp z.2).resolve_left hz⟩
      left_inv := fun s ↦ by
        cases s with
        | inl x => simp [x.2]
        | inr y =>
          have hyX : y.1 ∉ X := Finset.disjoint_right.mp hdisjXY y.2
          simp [hyX]
      right_inv := fun z ↦ by
        by_cases hz : z.1 ∈ X <;> simp [hz] }
  have hli_sum :
      LinearIndependent (ZMod p)
        (Sum.elim (fun x : X ↦ (x : Fin n → ZMod p)) (fun y : Y ↦ (y : Fin n → ZMod p))) := by
    have hv₁ : LinearIndependent (ZMod p) (fun x : X ↦ (⟨x.1, hXV ▸
        Submodule.subset_span (Finset.mem_coe.mpr x.2)⟩ : V)) := by
      refine hliX.of_comp V.subtype
    have hv₂ : LinearIndependent (ZMod p) (fun y : Y ↦ (⟨y.1, hYW ▸
        Submodule.subset_span (Finset.mem_coe.mpr y.2)⟩ : W)) := by
      refine hliY.of_comp W.subtype
    simpa only [Function.comp_def, Submodule.coe_subtype] using
      hdisj.linearIndependent_sum hv₁ hv₂
  have hli_union :
      LinearIndependent (ZMod p)
        (fun z : (X ∪ Y : Finset (Fin n → ZMod p)) ↦ (z : Fin n → ZMod p)) := by
    have hcomp :
        (fun z : (X ∪ Y : Finset (Fin n → ZMod p)) ↦ (z : Fin n → ZMod p)) ∘ e =
          Sum.elim (fun x : X ↦ (x : Fin n → ZMod p)) (fun y : Y ↦ (y : Fin n → ZMod p)) := by
      funext s
      cases s <;> rfl
    rw [← linearIndependent_equiv e]
    rwa [hcomp]
  exact ⟨hfinrank, isMinimalGenSet_iff_linearIndependent.mpr hli_union, hspan_union⟩

/-- If the only $\mathbb{F}_p$-linear relation $\sum_{x \in X} \alpha_x x = 0$ on a finite set
$X \subseteq \mathbb{F}_p^n$ is the trivial one $\alpha = 0$, then $X$ is a minimal generating
set. -/
theorem fact_linear {X : Finset (Fin n → ZMod p)}
    (h : ∀ α : X → ZMod p, (∑ x : X, α x • (x : Fin n → ZMod p)) = 0 → ∀ x, α x = 0) :
    IsMinimalGenSet X := by
  rw [isMinimalGenSet_iff_linearIndependent, Fintype.linearIndependent_iff]
  exact h

/-- Given subspaces $V, H \le \mathbb{F}_p^n$ with $V \sqcap H = \bot$ and a vector $w \notin V$,
the enlarged subspace $V \sqcup (\mathbb{F}_p \cdot w)$ meets $H$ trivially if and only if the
coset $V + w$ is disjoint from $H$. -/
theorem fact_join {V H : Submodule (ZMod p) (Fin n → ZMod p)}
    (hVH : V ⊓ H = ⊥) {w : Fin n → ZMod p} (hw : w ∉ V) :
    (V ⊔ (ZMod p ∙ w)) ⊓ H = ⊥ ↔ coset V w ∩ (H : Set (Fin n → ZMod p)) = ∅ := by
  constructor
  · intro hinf
    rw [Set.eq_empty_iff_forall_notMem]
    intro x ⟨hxcos, hxH⟩
    have hxsup : x ∈ V ⊔ (ZMod p ∙ w) := coset_subset_sup_span V w hxcos
    have hx0 : x = 0 := by
      have hxbot : x ∈ (V ⊔ (ZMod p ∙ w)) ⊓ H := ⟨hxsup, hxH⟩
      rw [hinf] at hxbot
      exact (Submodule.mem_bot (ZMod p)).mp hxbot
    exact zero_notMem_coset_of_notMem hw (hx0 ▸ hxcos)
  · intro hempty
    rw [eq_bot_iff]
    intro h ⟨hsup, hH⟩
    have hsup' : h ∈ V ⊔ (ZMod p ∙ w) := hsup
    rw [Submodule.mem_sup] at hsup'
    obtain ⟨v, hv, u, hu, rfl⟩ := hsup'
    rw [Submodule.mem_span_singleton] at hu
    obtain ⟨α, rfl⟩ := hu
    by_cases hα : α = 0
    · subst hα
      simp only [zero_smul, add_zero] at hH ⊢
      have hvbot : v ∈ V ⊓ H := ⟨hv, hH⟩
      rw [hVH] at hvbot
      exact hvbot
    · have hmemH : α⁻¹ • (v + α • w) ∈ H := H.smul_mem α⁻¹ hH
      have hmemC : α⁻¹ • (v + α • w) ∈ coset V w := by
        rw [smul_add, inv_smul_smul₀ hα, mem_coset_iff, add_sub_cancel_right]
        exact V.smul_mem α⁻¹ hv
      have hcontra : α⁻¹ • (v + α • w) ∈ coset V w ∩ (H : Set (Fin n → ZMod p)) :=
        ⟨hmemC, hmemH⟩
      rw [hempty] at hcontra
      exact False.elim hcontra

end MinimalGenSetAndFacts

section GSPDefinitionAndExtension

/-- Promise predicate for $\mathsf{GSP}(p, n, k)$: $S \le \mathbb{F}_p^n$ has rank $k$ and
$f : \mathbb{F}_p^n \to X$ satisfies $f(x) = f(y) \iff x - y \in S$ for all
$x, y \in \mathbb{F}_p^n$. -/
@[expose] def IsGSPFunction (p n k : ℕ) [Fact p.Prime] {X : Type*}
    (S : Submodule (ZMod p) (Fin n → ZMod p)) (f : (Fin n → ZMod p) → X) : Prop :=
  Module.finrank (ZMod p) S = k ∧ ∀ x y : Fin n → ZMod p, f x = f y ↔ x - y ∈ S

/-- Definitional equality for `Papers.arxiv_1907_07367.IsGSPFunction`. -/
lemma isGSPFunction_def (p n k : ℕ) [Fact p.Prime] {X : Type*}
    (S : Submodule (ZMod p) (Fin n → ZMod p)) (f : (Fin n → ZMod p) → X) :
    IsGSPFunction p n k S f =
      (Module.finrank (ZMod p) S = k ∧ ∀ x y : Fin n → ZMod p, f x = f y ↔ x - y ∈ S) :=
  rfl

/-- Unfolding characterization of `Papers.arxiv_1907_07367.IsGSPFunction`. -/
lemma isGSPFunction_iff {p n k : ℕ} [Fact p.Prime] {X : Type*}
    {S : Submodule (ZMod p) (Fin n → ZMod p)} {f : (Fin n → ZMod p) → X} :
    IsGSPFunction p n k S f ↔
      Module.finrank (ZMod p) S = k ∧ ∀ x y : Fin n → ZMod p, f x = f y ↔ x - y ∈ S :=
  Iff.rfl

/-- Extracts the rank condition $\dim_{\mathbb{F}_p} S = k$ from
`Papers.arxiv_1907_07367.IsGSPFunction`. -/
lemma IsGSPFunction.finrank_eq {p n k : ℕ} [Fact p.Prime] {X : Type*}
    {S : Submodule (ZMod p) (Fin n → ZMod p)} {f : (Fin n → ZMod p) → X}
    (hf : IsGSPFunction p n k S f) :
    Module.finrank (ZMod p) S = k :=
  hf.1

/-- Extracts the collision equivalence $f(x) = f(y) \iff x - y \in S$ from
`Papers.arxiv_1907_07367.IsGSPFunction`. -/
lemma IsGSPFunction.eq_iff {p n k : ℕ} [Fact p.Prime] {X : Type*}
    {S : Submodule (ZMod p) (Fin n → ZMod p)} {f : (Fin n → ZMod p) → X}
    (hf : IsGSPFunction p n k S f) (x y : Fin n → ZMod p) :
    f x = f y ↔ x - y ∈ S :=
  hf.2 x y

/-- The hidden subgroup $S$ in `Papers.arxiv_1907_07367.IsGSPFunction` is uniquely determined by
$f$. -/
theorem IsGSPFunction.unique {p n k : ℕ} [Fact p.Prime] {X : Type*}
    {S₁ S₂ : Submodule (ZMod p) (Fin n → ZMod p)} {f : (Fin n → ZMod p) → X}
    (h₁ : IsGSPFunction p n k S₁ f) (h₂ : IsGSPFunction p n k S₂ f) :
    S₁ = S₂ := by
  ext x
  have h1 := h₁.eq_iff x 0
  have h2 := h₂.eq_iff x 0
  rw [sub_zero] at h1 h2
  exact h1.symm.trans h2

/-- Existential promise predicate asserting that $f : \mathbb{F}_p^n \to X$ is a valid
$\mathsf{GSP}(p, n, k)$ oracle for some rank-$k$ subgroup $S \le \mathbb{F}_p^n$. -/
@[expose] def HasGSPPromise (p n k : ℕ) [Fact p.Prime] {X : Type*}
    (f : (Fin n → ZMod p) → X) : Prop :=
  ∃ S, IsGSPFunction p n k S f

/-- Definitional equality for `Papers.arxiv_1907_07367.HasGSPPromise`. -/
lemma hasGSPPromise_def (p n k : ℕ) [Fact p.Prime] {X : Type*} (f : (Fin n → ZMod p) → X) :
    HasGSPPromise p n k f = ∃ S, IsGSPFunction p n k S f :=
  rfl

/-- Unfolding characterization of `Papers.arxiv_1907_07367.HasGSPPromise`. -/
lemma hasGSPPromise_iff {p n k : ℕ} [Fact p.Prime] {X : Type*} {f : (Fin n → ZMod p) → X} :
    HasGSPPromise p n k f ↔ ∃ S, IsGSPFunction p n k S f :=
  Iff.rfl

/-- The quotient space $\mathbb{F}_p^n / S$ has cardinality $p^{n - \dim_{\mathbb{F}_p} S}$. -/
theorem card_quotient_eq {p n : ℕ} [Fact p.Prime] (S : Submodule (ZMod p) (Fin n → ZMod p)) :
    Fintype.card ((Fin n → ZMod p) ⧸ S) = p ^ (n - Module.finrank (ZMod p) S) := by
  have hrank : Module.finrank (ZMod p) ((Fin n → ZMod p) ⧸ S) = n - Module.finrank (ZMod p) S := by
    have hsum := Submodule.finrank_quotient_add_finrank S
    rw [Module.finrank_fin_fun] at hsum
    omega
  rw [Module.card_eq_pow_finrank (K := ZMod p) (V := (Fin n → ZMod p) ⧸ S), ZMod.card, hrank]

/-- Composing the quotient projection $\mathbb{F}_p^n \twoheadrightarrow \mathbb{F}_p^n / S$ with
any injection $\sigma : (\mathbb{F}_p^n / S) \hookrightarrow X$ yields a valid
$\mathsf{GSP}(p, n, k)$ oracle for $S$ whenever $\dim_{\mathbb{F}_p} S = k$. -/
theorem isGSPFunction_comp_mkQ {p n k : ℕ} [Fact p.Prime] {X : Type*}
    {S : Submodule (ZMod p) (Fin n → ZMod p)} (hS : Module.finrank (ZMod p) S = k)
    (σ : ((Fin n → ZMod p) ⧸ S) ↪ X) :
    IsGSPFunction p n k S (fun x ↦ σ (Submodule.Quotient.mk x)) := by
  refine ⟨hS, fun x y ↦ ?_⟩
  rw [σ.injective.eq_iff, Submodule.Quotient.eq]

/-- For a rank-$k$ subgroup $S \le \mathbb{F}_p^n$ and a finite codomain $X$, there exists a
$\mathsf{GSP}(p, n, k)$ oracle for $S$ if and only if $p^{n - k} \le |X|$. -/
theorem exists_isGSPFunction_iff {p n k : ℕ} [Fact p.Prime] {X : Type*} [Fintype X]
    {S : Submodule (ZMod p) (Fin n → ZMod p)} (hS : Module.finrank (ZMod p) S = k) :
    (∃ f : (Fin n → ZMod p) → X, IsGSPFunction p n k S f) ↔ p ^ (n - k) ≤ Fintype.card X := by
  constructor
  · rintro ⟨f, hf⟩
    let σ : ((Fin n → ZMod p) ⧸ S) → X := Quotient.lift f fun x y hxy ↦
      (hf.eq_iff x y).mpr (by
        have hmk : (Submodule.Quotient.mk (p := S) x : (Fin n → ZMod p) ⧸ S) =
            Submodule.Quotient.mk (p := S) y := Quotient.sound hxy
        exact (Submodule.Quotient.eq S).mp hmk)
    have hσ_inj : Function.Injective σ := by
      intro q₁ q₂ heq
      induction q₁ using Quotient.inductionOn with
      | h x =>
        induction q₂ using Quotient.inductionOn with
        | h y =>
          exact (Submodule.Quotient.eq S).mpr ((hf.eq_iff x y).mp heq)
    have hle := Fintype.card_le_of_injective σ hσ_inj
    rwa [card_quotient_eq, hS] at hle
  · intro hle
    have hcard : Fintype.card ((Fin n → ZMod p) ⧸ S) ≤ Fintype.card X := by
      rw [card_quotient_eq, hS]
      exact hle
    obtain ⟨σ⟩ := Function.Embedding.nonempty_iff_card_le.mpr hcard
    exact ⟨fun x ↦ σ (Submodule.Quotient.mk x), isGSPFunction_comp_mkQ hS σ⟩

/-- Exact counting lemma for quotient embeddings extending a collision-consistent partial
assignment: given $S \le \mathbb{F}_p^n$ of rank $k$, a finite query set $Q$, and $g$ satisfying
$g(x) = g(y) \iff x - y \in S$ on $Q$, the number of embeddings
$\sigma : (\mathbb{F}_p^n / S) \hookrightarrow X$ agreeing with $g$ on $Q$ equals the falling
factorial $(|X| - |g(Q)|)_{p^{n - k} - |g(Q)|}$, which is independent of $S$. -/
theorem card_quotient_embedding_agree_on {p n k : ℕ} [Fact p.Prime] {X : Type*} [Fintype X]
    [DecidableEq X] {S : Submodule (ZMod p) (Fin n → ZMod p)}
    (hS : Module.finrank (ZMod p) S = k) (Q : Finset (Fin n → ZMod p))
    (g : (Fin n → ZMod p) → X) (hcons : ∀ x ∈ Q, ∀ y ∈ Q, g x = g y ↔ x - y ∈ S) :
    Nat.card {σ : ((Fin n → ZMod p) ⧸ S) ↪ X //
        ∀ x ∈ Q, σ (Submodule.Quotient.mk x) = g x} =
      Nat.descFactorial (Fintype.card X - (Q.image g).card)
        (p ^ (n - k) - (Q.image g).card) := by
  classical
  let qQ : Finset ((Fin n → ZMod p) ⧸ S) := Q.image (Submodule.Quotient.mk (p := S))
  let gQ : Finset X := Q.image g
  have hcard_qQ : qQ.card = gQ.card := by
    refine Finset.card_bij (fun q hq ↦ g (Finset.mem_image.mp hq).choose) ?_ ?_ ?_
    · intro q hq
      have hspec := (Finset.mem_image.mp hq).choose_spec
      exact Finset.mem_image_of_mem g hspec.1
    · intro q₁ hq₁ q₂ hq₂ heq
      have h1 := (Finset.mem_image.mp hq₁).choose_spec
      have h2 := (Finset.mem_image.mp hq₂).choose_spec
      have hsub := (hcons _ h1.1 _ h2.1).mp heq
      rw [← h1.2, ← h2.2, Submodule.Quotient.eq]
      exact hsub
    · intro y hy
      obtain ⟨x, hxQ, rfl⟩ := Finset.mem_image.mp hy
      have hqx : Submodule.Quotient.mk (p := S) x ∈ qQ := Finset.mem_image_of_mem _ hxQ
      refine ⟨Submodule.Quotient.mk (p := S) x, hqx, ?_⟩
      have hspec := (Finset.mem_image.mp hqx).choose_spec
      exact (hcons _ hspec.1 _ hxQ).mpr ((Submodule.Quotient.eq S).mp hspec.2)
  let baseVal : {q : (Fin n → ZMod p) ⧸ S // q ∈ qQ} → X :=
    fun q ↦ g (Finset.mem_image.mp q.2).choose
  have hbase_eq : ∀ x (hx : x ∈ Q),
      baseVal ⟨Submodule.Quotient.mk x, Finset.mem_image_of_mem _ hx⟩ = g x := by
    intro x hx
    have hspec := (Finset.mem_image.mp (Finset.mem_image_of_mem
      (Submodule.Quotient.mk (p := S)) hx)).choose_spec
    exact (hcons _ hspec.1 _ hx).mpr ((Submodule.Quotient.eq S).mp hspec.2)
  have hbase_mem : ∀ q, baseVal q ∈ gQ := by
    intro q
    have hspec := (Finset.mem_image.mp q.2).choose_spec
    exact Finset.mem_image_of_mem g hspec.1
  have hbase_inj : Function.Injective baseVal := by
    intro q₁ q₂ heq
    have h1 := (Finset.mem_image.mp q₁.2).choose_spec
    have h2 := (Finset.mem_image.mp q₂.2).choose_spec
    apply Subtype.ext
    rw [← h1.2, ← h2.2, Submodule.Quotient.eq]
    exact (hcons _ h1.1 _ h2.1).mp heq
  let e : {σ : ((Fin n → ZMod p) ⧸ S) ↪ X //
        ∀ x ∈ Q, σ (Submodule.Quotient.mk x) = g x} ≃
      ({q : (Fin n → ZMod p) ⧸ S // q ∉ qQ} ↪ {y : X // y ∉ gQ}) :=
    { toFun := fun ⟨σ, hσ⟩ ↦
        { toFun := fun q ↦ ⟨σ q.1, by
            intro hmem
            obtain ⟨x, hxQ, hgx⟩ := Finset.mem_image.mp hmem
            have h1 : σ q.1 = σ (Submodule.Quotient.mk x) := by
              rw [hσ x hxQ, hgx]
            have hqeq := σ.injective h1
            exact q.2 (hqeq ▸ Finset.mem_image_of_mem _ hxQ)⟩
          inj' := fun q₁ q₂ heq ↦ Subtype.ext (σ.injective (congrArg Subtype.val heq)) }
      invFun := fun τ ↦
        ⟨{ toFun := fun q ↦
            if hq : q ∈ qQ then baseVal ⟨q, hq⟩ else (τ ⟨q, hq⟩).1
           inj' := fun q₁ q₂ heq ↦ by
            dsimp only at heq
            by_cases h₁ : q₁ ∈ qQ <;> by_cases h₂ : q₂ ∈ qQ
            · rw [dite_eq_left h₁, dite_eq_left h₂] at heq
              exact congrArg Subtype.val (hbase_inj heq)
            · rw [dite_eq_left h₁, dite_eq_right h₂] at heq
              exact False.elim ((τ ⟨q₂, h₂⟩).2 (heq ▸ hbase_mem ⟨q₁, h₁⟩))
            · rw [dite_eq_right h₁, dite_eq_left h₂] at heq
              exact False.elim ((τ ⟨q₁, h₁⟩).2 (heq.symm ▸ hbase_mem ⟨q₂, h₂⟩))
            · rw [dite_eq_right h₁, dite_eq_right h₂] at heq
              exact congrArg Subtype.val (τ.injective (Subtype.ext heq)) },
         fun x hxQ ↦ by
          have hqx : Submodule.Quotient.mk (p := S) x ∈ qQ := Finset.mem_image_of_mem _ hxQ
          change (if h : Submodule.Quotient.mk (p := S) x ∈ qQ then
            baseVal ⟨Submodule.Quotient.mk (p := S) x, h⟩
            else (τ ⟨Submodule.Quotient.mk (p := S) x, h⟩).1) = g x
          rw [dite_eq_left hqx]
          exact hbase_eq x hxQ⟩
      left_inv := fun ⟨σ, hσ⟩ ↦ by
        apply Subtype.ext
        ext q
        change (if hq : q ∈ qQ then baseVal ⟨q, hq⟩ else σ q) = σ q
        by_cases hq : q ∈ qQ
        · rw [dite_eq_left hq]
          have hspec := (Finset.mem_image.mp hq).choose_spec
          change g (Finset.mem_image.mp hq).choose = σ q
          exact (hσ _ hspec.1).symm.trans (congrArg σ hspec.2)
        · rw [dite_eq_right hq]
      right_inv := fun τ ↦ by
        ext q
        change (if hq : q.1 ∈ qQ then baseVal ⟨q.1, hq⟩ else (τ ⟨q.1, hq⟩).1) = (τ q).1
        rw [dite_eq_right q.2] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_embedding_eq]
  have hcard_dom :
      Fintype.card {q : (Fin n → ZMod p) ⧸ S // q ∉ qQ} = p ^ (n - k) - gQ.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, card_quotient_eq, hS, hcard_qQ]
  have hcard_cod : Fintype.card {y : X // y ∉ gQ} = Fintype.card X - gQ.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  rw [hcard_dom, hcard_cod]

/-- Exact counting lemma for $\mathsf{GSP}(p, n, k)$ functions with hidden subgroup $S$ agreeing
with a collision-consistent partial assignment $g$ on a finite query set $Q$: the number of such
oracles equals $(|X| - |g(Q)|)_{p^{n - k} - |g(Q)|}$, independent of $S$. -/
theorem card_isGSPFunction_agree_on {p n k : ℕ} [Fact p.Prime] {X : Type*} [Fintype X]
    [DecidableEq X] {S : Submodule (ZMod p) (Fin n → ZMod p)}
    (hS : Module.finrank (ZMod p) S = k) (Q : Finset (Fin n → ZMod p))
    (g : (Fin n → ZMod p) → X) (hcons : ∀ x ∈ Q, ∀ y ∈ Q, g x = g y ↔ x - y ∈ S) :
    Nat.card {f : (Fin n → ZMod p) → X //
        IsGSPFunction p n k S f ∧ ∀ x ∈ Q, f x = g x} =
      Nat.descFactorial (Fintype.card X - (Q.image g).card)
        (p ^ (n - k) - (Q.image g).card) := by
  let e : {σ : ((Fin n → ZMod p) ⧸ S) ↪ X //
        ∀ x ∈ Q, σ (Submodule.Quotient.mk x) = g x} ≃
      {f : (Fin n → ZMod p) → X // IsGSPFunction p n k S f ∧ ∀ x ∈ Q, f x = g x} :=
    { toFun := fun ⟨σ, hσ⟩ ↦
        ⟨fun x ↦ σ (Submodule.Quotient.mk x), isGSPFunction_comp_mkQ hS σ, hσ⟩
      invFun := fun ⟨f, hf, hfg⟩ ↦
        ⟨{ toFun := Quotient.lift f fun x y hxy ↦
            (hf.eq_iff x y).mpr (by
              have hmk : (Submodule.Quotient.mk (p := S) x : (Fin n → ZMod p) ⧸ S) =
                  Submodule.Quotient.mk (p := S) y := Quotient.sound hxy
              exact (Submodule.Quotient.eq S).mp hmk)
           inj' := fun q₁ q₂ heq ↦ by
            induction q₁ using Quotient.inductionOn with
            | h x =>
              induction q₂ using Quotient.inductionOn with
              | h y =>
                exact (Submodule.Quotient.eq S).mpr ((hf.eq_iff x y).mp heq) },
         fun x hx ↦ hfg x hx⟩
      left_inv := fun ⟨σ, _⟩ ↦ by
        apply Subtype.ext
        ext q
        induction q using Quotient.inductionOn with
        | h x => rfl
      right_inv := fun ⟨f, _, _⟩ ↦ by
        apply Subtype.ext
        funext x
        rfl }
  rw [← Nat.card_congr e]
  exact card_quotient_embedding_agree_on hS Q g hcons

/-- Partial-oracle extension lemma: if $p^{n - k} \le |X|$, $\dim_{\mathbb{F}_p} S = k$, and
$g : \mathbb{F}_p^n \to X$ satisfies $g(x) = g(y) \iff x - y \in S$ on a finite query set $Q$,
then $g|_Q$ extends to a valid $\mathsf{GSP}(p, n, k)$ oracle $f$ for $S$. -/
theorem exists_isGSPFunction_of_eq_on {p n k : ℕ} [Fact p.Prime] {X : Type*} [Fintype X]
    (hX : p ^ (n - k) ≤ Fintype.card X)
    {S : Submodule (ZMod p) (Fin n → ZMod p)} (hS : Module.finrank (ZMod p) S = k)
    (Q : Finset (Fin n → ZMod p)) (g : (Fin n → ZMod p) → X)
    (hcons : ∀ x ∈ Q, ∀ y ∈ Q, g x = g y ↔ x - y ∈ S) :
    ∃ f : (Fin n → ZMod p) → X, IsGSPFunction p n k S f ∧ ∀ x ∈ Q, f x = g x := by
  classical
  have hcard := card_isGSPFunction_agree_on hS Q g hcons
  have hpos : 0 < Nat.descFactorial (Fintype.card X - (Q.image g).card)
      (p ^ (n - k) - (Q.image g).card) := by
    rw [Nat.descFactorial_pos]
    exact Nat.sub_le_sub_right hX _
  rw [← hcard] at hpos
  obtain ⟨⟨f, hf, hfg⟩⟩ := (Nat.card_pos_iff.mp hpos).1
  exact ⟨f, hf, hfg⟩

end GSPDefinitionAndExtension

section QuerySolversAndDiffSet

/-- A deterministic decision tree $T$ solves $\mathsf{GSP}(p, n, k)$ over codomain $X$ if for
every rank-$k$ subgroup $S \le \mathbb{F}_p^n$ and every valid oracle $f$, $T$ outputs $S$. -/
@[expose] def SolvesGSPDet (p n k : ℕ) [Fact p.Prime] (X : Type*)
    (T : QueryComplexity.DTree (Fin n → ZMod p) X (Submodule (ZMod p) (Fin n → ZMod p))) : Prop :=
  ∀ S f, IsGSPFunction p n k S f → T.eval f = S

/-- Definitional equality for `Papers.arxiv_1907_07367.SolvesGSPDet`. -/
lemma solvesGSPDet_def (p n k : ℕ) [Fact p.Prime] (X : Type*)
    (T : QueryComplexity.DTree (Fin n → ZMod p) X (Submodule (ZMod p) (Fin n → ZMod p))) :
    SolvesGSPDet p n k X T = ∀ S f, IsGSPFunction p n k S f → T.eval f = S :=
  rfl

/-- Unfolding characterization of `Papers.arxiv_1907_07367.SolvesGSPDet`. -/
lemma solvesGSPDet_iff {p n k : ℕ} [Fact p.Prime] {X : Type*}
    {T : QueryComplexity.DTree (Fin n → ZMod p) X (Submodule (ZMod p) (Fin n → ZMod p))} :
    SolvesGSPDet p n k X T ↔ ∀ S f, IsGSPFunction p n k S f → T.eval f = S :=
  Iff.rfl

/-- A nonadaptive deterministic query algorithm `alg` solves $\mathsf{GSP}(p, n, k)$ over codomain
$X$ if for every rank-$k$ subgroup $S \le \mathbb{F}_p^n$ and every valid oracle $f$, `alg`
outputs $S$. -/
@[expose] def SolvesGSPNonadaptive (p n k : ℕ) [Fact p.Prime] (X : Type*)
    (alg : NonadaptiveAlg (Fin n → ZMod p) X
      (Submodule (ZMod p) (Fin n → ZMod p))) : Prop :=
  ∀ S f, IsGSPFunction p n k S f → alg.eval f = S

/-- Definitional equality for `Papers.arxiv_1907_07367.SolvesGSPNonadaptive`. -/
lemma solvesGSPNonadaptive_def (p n k : ℕ) [Fact p.Prime] (X : Type*)
    (alg : NonadaptiveAlg (Fin n → ZMod p) X
      (Submodule (ZMod p) (Fin n → ZMod p))) :
    SolvesGSPNonadaptive p n k X alg = ∀ S f, IsGSPFunction p n k S f → alg.eval f = S :=
  rfl

/-- Unfolding characterization of `Papers.arxiv_1907_07367.SolvesGSPNonadaptive`. -/
lemma solvesGSPNonadaptive_iff {p n k : ℕ} [Fact p.Prime] {X : Type*}
    {alg : NonadaptiveAlg (Fin n → ZMod p) X
      (Submodule (ZMod p) (Fin n → ZMod p))} :
    SolvesGSPNonadaptive p n k X alg ↔ ∀ S f, IsGSPFunction p n k S f → alg.eval f = S :=
  Iff.rfl

/-- A randomized decision tree $R$ solves $\mathsf{GSP}(p, n, k)$ over codomain $X$ with error at
most $\varepsilon$ if for every rank-$k$ subgroup $S \le \mathbb{F}_p^n$ and every valid oracle
$f$, the error probability on $(f, S)$ is at most $\varepsilon$. -/
@[expose] def SolvesGSPRand (p n k : ℕ) [Fact p.Prime] (X : Type*)
    (R : FinRandDTree (Fin n → ZMod p) X (Submodule (ZMod p) (Fin n → ZMod p)))
    (ε : ℝ) : Prop :=
  ∀ S f, IsGSPFunction p n k S f → R.errorProb f S ≤ ε

/-- Definitional equality for `Papers.arxiv_1907_07367.SolvesGSPRand`. -/
lemma solvesGSPRand_def (p n k : ℕ) [Fact p.Prime] (X : Type*)
    (R : FinRandDTree (Fin n → ZMod p) X (Submodule (ZMod p) (Fin n → ZMod p)))
    (ε : ℝ) :
    SolvesGSPRand p n k X R ε = ∀ S f, IsGSPFunction p n k S f → R.errorProb f S ≤ ε :=
  rfl

/-- Unfolding characterization of `Papers.arxiv_1907_07367.SolvesGSPRand`. -/
lemma solvesGSPRand_iff {p n k : ℕ} [Fact p.Prime] {X : Type*}
    {R : FinRandDTree (Fin n → ZMod p) X (Submodule (ZMod p) (Fin n → ZMod p))}
    {ε : ℝ} :
    SolvesGSPRand p n k X R ε ↔ ∀ S f, IsGSPFunction p n k S f → R.errorProb f S ≤ ε :=
  Iff.rfl

/-- Embedding a deterministic $\mathsf{GSP}(p, n, k)$ solver via
`PaperLib.QueryComplexity.FinRandDTree.ofDTree` yields a randomized solver with error
probability $0$. -/
theorem SolvesGSPDet.solvesGSPRand {p n k : ℕ} [Fact p.Prime] {X : Type*}
    {T : QueryComplexity.DTree (Fin n → ZMod p) X (Submodule (ZMod p) (Fin n → ZMod p))}
    (hT : SolvesGSPDet p n k X T) :
    SolvesGSPRand p n k X (FinRandDTree.ofDTree T) 0 := by
  intro S f hf
  rw [FinRandDTree.errorProb_ofDTree_eq_zero (hT S f hf)]

/-- Compiling a nonadaptive $\mathsf{GSP}(p, n, k)$ solver via
`PaperLib.QueryComplexity.NonadaptiveAlg.toDTree` yields a deterministic decision-tree solver. -/
theorem SolvesGSPNonadaptive.solvesGSPDet {p n k : ℕ} [Fact p.Prime] {X : Type*}
    {alg : NonadaptiveAlg (Fin n → ZMod p) X
      (Submodule (ZMod p) (Fin n → ZMod p))}
    (halg : SolvesGSPNonadaptive p n k X alg) :
    SolvesGSPDet p n k X alg.toDTree := by
  intro S f hf
  rw [NonadaptiveAlg.eval_toDTree]
  exact halg S f hf

/-- The pairwise difference set $T_Q = \{q_1 - q_2 \mid q_1, q_2 \in Q\}$ associated with a finite
set of queries $Q \subseteq \mathbb{F}_p^n$. -/
def diffSet {p n : ℕ} [Fact p.Prime] (Q : Finset (Fin n → ZMod p)) : Finset (Fin n → ZMod p) :=
  Q.biUnion (fun q₁ ↦ Q.image (fun q₂ ↦ q₁ - q₂))

/-- Definitional equality for `Papers.arxiv_1907_07367.diffSet`. -/
lemma diffSet_def {p n : ℕ} [Fact p.Prime] (Q : Finset (Fin n → ZMod p)) :
    diffSet Q = Q.biUnion (fun q₁ ↦ Q.image (fun q₂ ↦ q₁ - q₂)) := by
  rfl

/-- Membership characterization of `Papers.arxiv_1907_07367.diffSet`:
$x \in T_Q \iff \exists q_1, q_2 \in Q,\; x = q_1 - q_2$. -/
lemma mem_diffSet_iff {p n : ℕ} [Fact p.Prime] {Q : Finset (Fin n → ZMod p)}
    {x : Fin n → ZMod p} :
    x ∈ diffSet Q ↔ ∃ q₁ ∈ Q, ∃ q₂ ∈ Q, x = q₁ - q₂ := by
  rw [diffSet_def, Finset.mem_biUnion]
  constructor
  · rintro ⟨q₁, hq₁, hx⟩
    rw [Finset.mem_image] at hx
    obtain ⟨q₂, hq₂, hEq⟩ := hx
    exact ⟨q₁, hq₁, q₂, hq₂, hEq.symm⟩
  · rintro ⟨q₁, hq₁, q₂, hq₂, rfl⟩
    exact ⟨q₁, hq₁, Finset.mem_image.mpr ⟨q₂, hq₂, rfl⟩⟩

/-- If $Q$ is nonempty, then $0 \in T_Q$. -/
lemma zero_mem_diffSet_of_nonempty {p n : ℕ} [Fact p.Prime] {Q : Finset (Fin n → ZMod p)}
    (hQ : Q.Nonempty) :
    (0 : Fin n → ZMod p) ∈ diffSet Q := by
  obtain ⟨q, hq⟩ := hQ
  exact mem_diffSet_iff.mpr ⟨q, hq, q, hq, (sub_self q).symm⟩

/-- The difference set $T_Q$ has cardinality at most $|Q|^2$. -/
theorem card_diffSet_le_sq {p n : ℕ} [Fact p.Prime] (Q : Finset (Fin n → ZMod p)) :
    (diffSet Q).card ≤ Q.card ^ 2 := by
  rw [diffSet_def, sq]
  calc (Q.biUnion (fun q₁ ↦ Q.image (fun q₂ ↦ q₁ - q₂))).card
      ≤ ∑ q₁ ∈ Q, (Q.image (fun q₂ ↦ q₁ - q₂)).card := Finset.card_biUnion_le
    _ ≤ ∑ _q₁ ∈ Q, Q.card := Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
    _ = Q.card * Q.card := by rw [Finset.sum_const, smul_eq_mul]

/-- The nonzero difference set $T_Q \setminus \{0\}$ has cardinality at most $|Q| (|Q| - 1)$. -/
theorem card_diffSet_erase_zero_le {p n : ℕ} [Fact p.Prime] (Q : Finset (Fin n → ZMod p)) :
    ((diffSet Q).erase 0).card ≤ Q.card * (Q.card - 1) := by
  have hsub :
      (diffSet Q).erase 0 ⊆ Q.biUnion (fun q₁ ↦ (Q.erase q₁).image (fun q₂ ↦ q₁ - q₂)) := by
    intro x hx
    rw [Finset.mem_erase, mem_diffSet_iff] at hx
    obtain ⟨hx0, q₁, hq₁, q₂, hq₂, rfl⟩ := hx
    refine Finset.mem_biUnion.mpr ⟨q₁, hq₁, Finset.mem_image.mpr ⟨q₂, ?_, rfl⟩⟩
    exact Finset.mem_erase.mpr ⟨fun h ↦ hx0 (by rw [h, sub_self]), hq₂⟩
  calc ((diffSet Q).erase 0).card
      ≤ (Q.biUnion (fun q₁ ↦ (Q.erase q₁).image (fun q₂ ↦ q₁ - q₂))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ q₁ ∈ Q, ((Q.erase q₁).image (fun q₂ ↦ q₁ - q₂)).card := Finset.card_biUnion_le
    _ ≤ ∑ q₁ ∈ Q, (Q.erase q₁).card := Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
    _ = ∑ _q₁ ∈ Q, (Q.card - 1) := Finset.sum_congr rfl fun q₁ hq₁ ↦ Finset.card_erase_of_mem hq₁
    _ = Q.card * (Q.card - 1) := by rw [Finset.sum_const, smul_eq_mul]

/-- The subspace spanned by the pairwise difference set $T_Q$ has dimension at most $|Q| - 1$. -/
theorem finrank_span_diffSet_le {p n : ℕ} [Fact p.Prime] (Q : Finset (Fin n → ZMod p)) :
    Module.finrank (ZMod p) (Submodule.span (ZMod p) (diffSet Q : Set (Fin n → ZMod p))) ≤
      Q.card - 1 := by
  rcases Q.eq_empty_or_nonempty with rfl | ⟨q₀, hq₀⟩
  · have hbot : Submodule.span (ZMod p) (diffSet (∅ : Finset (Fin n → ZMod p)) :
        Set (Fin n → ZMod p)) = ⊥ := by
      simp [diffSet_def]
    rw [hbot, finrank_bot]
    exact Nat.zero_le _
  · let T₀ : Finset (Fin n → ZMod p) := (Q.erase q₀).image (fun q ↦ q - q₀)
    have hle : Submodule.span (ZMod p) (diffSet Q : Set (Fin n → ZMod p)) ≤
        Submodule.span (ZMod p) (T₀ : Set (Fin n → ZMod p)) := by
      rw [Submodule.span_le]
      intro x hx
      rw [Finset.mem_coe, mem_diffSet_iff] at hx
      obtain ⟨q₁, hq₁, q₂, hq₂, rfl⟩ := hx
      have hmem : ∀ q ∈ Q, q - q₀ ∈ Submodule.span (ZMod p) (T₀ : Set (Fin n → ZMod p)) := by
        intro q hq
        by_cases hqq₀ : q = q₀
        · subst hqq₀
          simpa only [sub_self] using Submodule.zero_mem _
        · exact Submodule.subset_span
            (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨q, Finset.mem_erase.mpr ⟨hqq₀, hq⟩, rfl⟩))
      have heq : q₁ - q₂ = (q₁ - q₀) - (q₂ - q₀) := by abel
      rw [heq]
      exact Submodule.sub_mem _ (hmem q₁ hq₁) (hmem q₂ hq₂)
    calc Module.finrank (ZMod p) (Submodule.span (ZMod p) (diffSet Q : Set (Fin n → ZMod p)))
        ≤ Module.finrank (ZMod p) (Submodule.span (ZMod p) (T₀ : Set (Fin n → ZMod p))) :=
          Submodule.finrank_mono hle
      _ ≤ T₀.card := finrank_span_le_card (T₀ : Set (Fin n → ZMod p)) |>.trans (by simp)
      _ ≤ (Q.erase q₀).card := Finset.card_image_le
      _ = Q.card - 1 := Finset.card_erase_of_mem hq₀

end QuerySolversAndDiffSet

section ExampleAndWitnesses

/-- The rank-$2$ hidden subgroup $S = \{0000, 0011, 0110, 0101\} \le \mathbb{F}_2^4$ from the
$4$-bit binary example of generalized Simon's problem. -/
def example1Subgroup : Submodule (ZMod 2) (Fin 4 → ZMod 2) :=
  Submodule.span (ZMod 2) ({![0, 0, 1, 1], ![0, 1, 1, 0]} : Set (Fin 4 → ZMod 2))

/-- Definitional equality for `Papers.arxiv_1907_07367.example1Subgroup`. -/
lemma example1Subgroup_def :
    example1Subgroup =
      Submodule.span (ZMod 2) ({![0, 0, 1, 1], ![0, 1, 1, 0]} : Set (Fin 4 → ZMod 2)) := by
  rfl

/-- The oracle $f : \mathbb{F}_2^4 \to \mathbb{F}_2^4$ from the $4$-bit binary example of
generalized Simon's problem, given by $f(x_0, x_1, x_2, x_3) = (0, 0, x_0, x_1 + x_2 + x_3)$. -/
def example1Func (x : Fin 4 → ZMod 2) : Fin 4 → ZMod 2 :=
  ![0, 0, x 0, x 1 + x 2 + x 3]

/-- Definitional equality for `Papers.arxiv_1907_07367.example1Func`. -/
lemma example1Func_def :
    example1Func = fun x : Fin 4 → ZMod 2 ↦ ![0, 0, x 0, x 1 + x 2 + x 3] := by
  rfl

/-- Pointwise evaluation of `Papers.arxiv_1907_07367.example1Func`. -/
lemma example1Func_apply (x : Fin 4 → ZMod 2) :
    example1Func x = ![0, 0, x 0, x 1 + x 2 + x 3] := by
  rfl

/-- Explicit membership characterization of `Papers.arxiv_1907_07367.example1Subgroup`: its four
elements are precisely $0000, 0011, 0110, 0101$. -/
theorem mem_example1Subgroup_iff (x : Fin 4 → ZMod 2) :
    x ∈ example1Subgroup ↔
      x = ![0, 0, 0, 0] ∨ x = ![0, 0, 1, 1] ∨ x = ![0, 1, 1, 0] ∨ x = ![0, 1, 0, 1] := by
  rw [example1Subgroup_def, Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, rfl⟩
    fin_cases a <;> fin_cases b
    · left; ext i; fin_cases i <;> decide
    · right; right; left; ext i; fin_cases i <;> decide
    · right; left; ext i; fin_cases i <;> decide
    · right; right; right; ext i; fin_cases i <;> decide
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, 0, by ext i; fin_cases i <;> decide⟩
    · exact ⟨1, 0, by ext i; fin_cases i <;> decide⟩
    · exact ⟨0, 1, by ext i; fin_cases i <;> decide⟩
    · exact ⟨1, 1, by ext i; fin_cases i <;> decide⟩

/-- Every entry of the $16$-row truth table of `Papers.arxiv_1907_07367.example1Func` matches
the $4$-bit binary example of generalized Simon's problem. -/
theorem example1Func_table :
    (example1Func ![0, 0, 0, 0] = ![0, 0, 0, 0] ∧
      example1Func ![0, 0, 1, 1] = ![0, 0, 0, 0] ∧
      example1Func ![0, 1, 1, 0] = ![0, 0, 0, 0] ∧
      example1Func ![0, 1, 0, 1] = ![0, 0, 0, 0]) ∧
    (example1Func ![0, 0, 0, 1] = ![0, 0, 0, 1] ∧
      example1Func ![0, 0, 1, 0] = ![0, 0, 0, 1] ∧
      example1Func ![0, 1, 1, 1] = ![0, 0, 0, 1] ∧
      example1Func ![0, 1, 0, 0] = ![0, 0, 0, 1]) ∧
    (example1Func ![1, 0, 0, 0] = ![0, 0, 1, 0] ∧
      example1Func ![1, 0, 1, 1] = ![0, 0, 1, 0] ∧
      example1Func ![1, 1, 1, 0] = ![0, 0, 1, 0] ∧
      example1Func ![1, 1, 0, 1] = ![0, 0, 1, 0]) ∧
    (example1Func ![1, 0, 0, 1] = ![0, 0, 1, 1] ∧
      example1Func ![1, 0, 1, 0] = ![0, 0, 1, 1] ∧
      example1Func ![1, 1, 1, 1] = ![0, 0, 1, 1] ∧
      example1Func ![1, 1, 0, 0] = ![0, 0, 1, 1]) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    (ext i; fin_cases i <;> decide)

/-- The pair `(example1Subgroup, example1Func)` satisfies the $\mathsf{GSP}(2, 4, 2)$ promise. -/
theorem isGSPFunction_example1 :
    IsGSPFunction 2 4 2 example1Subgroup example1Func := by
  refine ⟨?_, ?_⟩
  · let v : Fin 2 → (Fin 4 → ZMod 2) := ![((![0, 0, 1, 1] : Fin 4 → ZMod 2)), ![0, 1, 1, 0]]
    have hli : LinearIndependent (ZMod 2) v := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have h1 := congr_fun hg 1
      have h3 := congr_fun hg 3
      simp only [v, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul] at h1 h3
      have hg0 : g 0 = 0 := by simpa using h3
      have hg1 : g 1 = 0 := by simpa using h1
      fin_cases i
      · exact hg0
      · exact hg1
    have hrange :
        Set.range v = ({![0, 0, 1, 1], ![0, 1, 1, 0]} : Set (Fin 4 → ZMod 2)) := by
      ext z
      simp [v, or_comm]
    rw [example1Subgroup_def, ← hrange, finrank_span_eq_card hli, Fintype.card_fin]
  · intro x y
    rw [mem_example1Subgroup_iff]
    have hker :
        example1Func x = example1Func y ↔
          (x - y) 0 = 0 ∧ (x - y) 1 + (x - y) 2 + (x - y) 3 = 0 := by
      constructor
      · intro h
        have h2 := congr_fun h 2
        have h3 := congr_fun h 3
        simp only [example1Func_apply, Matrix.cons_val] at h2 h3
        refine ⟨sub_eq_zero.mpr h2, ?_⟩
        simp only [Pi.sub_apply]
        have hsum : x 1 - y 1 + (x 2 - y 2) + (x 3 - y 3) =
            (x 1 + x 2 + x 3) - (y 1 + y 2 + y 3) := by ring
        rw [hsum, h3, sub_self]
      · rintro ⟨h0, h123⟩
        ext i
        fin_cases i
        · rfl
        · rfl
        · simp only [example1Func_apply]
          exact sub_eq_zero.mp h0
        · simp only [example1Func_apply]
          simp only [Pi.sub_apply] at h123
          have hsum : (x 1 + x 2 + x 3) - (y 1 + y 2 + y 3) =
              x 1 - y 1 + (x 2 - y 2) + (x 3 - y 3) := by ring
          exact sub_eq_zero.mp (hsum.trans h123)
    rw [hker]
    set d : Fin 4 → ZMod 2 := x - y
    have hd : d = ![d 0, d 1, d 2, d 3] := by
      ext i; fin_cases i <;> rfl
    rw [hd]
    generalize d 0 = a0, d 1 = a1, d 2 = a2, d 3 = a3
    fin_cases a0 <;> fin_cases a1 <;> fin_cases a2 <;> fin_cases a3 <;> decide

/-- Exhaustive nonadaptive query algorithm for $\mathsf{GSP}(p, n, k)$ querying every element of
$\mathbb{F}_p^n$ and returning the unique hidden subgroup whenever the queried function satisfies
the promise (and $\bot$ otherwise). -/
noncomputable def exhaustiveNonadaptiveAlg (p n k : ℕ) [Fact p.Prime] (X : Type*) :
    NonadaptiveAlg (Fin n → ZMod p) X
      (Submodule (ZMod p) (Fin n → ZMod p)) where
  querySet := Finset.univ
  decide ans := by
    classical
    exact if h : ∃ S, IsGSPFunction p n k S (fun x ↦ ans ⟨x, Finset.mem_univ x⟩)
      then h.choose else ⊥

/-- Definitional equality for `Papers.arxiv_1907_07367.exhaustiveNonadaptiveAlg`. -/
lemma exhaustiveNonadaptiveAlg_def (p n k : ℕ) [Fact p.Prime] (X : Type*) :
    exhaustiveNonadaptiveAlg p n k X =
      ⟨Finset.univ, fun ans ↦ by
        classical
        exact if h : ∃ S, IsGSPFunction p n k S (fun x ↦ ans ⟨x, Finset.mem_univ x⟩)
          then h.choose else ⊥⟩ := by
  rfl

/-- The exhaustive nonadaptive algorithm solves $\mathsf{GSP}(p, n, k)$ over every codomain $X$,
witnessing joint non-vacuity of `Papers.arxiv_1907_07367.SolvesGSPNonadaptive`,
`Papers.arxiv_1907_07367.SolvesGSPDet`, and `Papers.arxiv_1907_07367.SolvesGSPRand`. -/
theorem solvesGSPNonadaptive_exhaustiveNonadaptiveAlg (p n k : ℕ) [Fact p.Prime] (X : Type*) :
    SolvesGSPNonadaptive p n k X (exhaustiveNonadaptiveAlg p n k X) := by
  classical
  intro S f hf
  rw [NonadaptiveAlg.eval_eq_decide, exhaustiveNonadaptiveAlg_def]
  have hex : ∃ S', IsGSPFunction p n k S' f := ⟨S, hf⟩
  simp only [dite_eq_left, hex]
  exact hex.choose_spec.unique hf

end ExampleAndWitnesses

end Papers.arxiv_1907_07367

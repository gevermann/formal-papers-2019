module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dingding Dong, "On Induced Subgraphs of the
   Hamming Graph", arXiv:1912.01780 (v3), https://arxiv.org/abs/1912.01780. Original paper
   copyright (c) 2019-2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1912_01780.Preliminaries

/-!
# Induced Bipartite Subgraphs of Hamming Graphs with Maximum Degree at Most `⌈√n⌉`

This module formalizes Dingding Dong's construction and analysis of induced bipartite subgraphs of
the $n$-dimensional $k$-ary Hamming graph $H(n, k)$ with strictly more than $\alpha(H(n, k))$
vertices and maximum degree at most $\lceil \sqrt{n} \rceil$:

1. **Zero-block vertex partition and coordinate-sum slices**: given any family
   `F : Fin q → Finset (Fin n)` of coordinate blocks, we partition `Fin n → ZMod k` into
   `Papers.arxiv_1912_01780.hammingZeroBlockSet` ($X$, vertices vanishing on at least one block
   `F j`) and `Papers.arxiv_1912_01780.hammingNonzeroBlockSet` ($Y$, vertices not vanishing on any
   block `F j`), refine each into `k` coordinate-sum slices
   `Papers.arxiv_1912_01780.hammingZeroBlockSlice` ($X_i$) and
   `Papers.arxiv_1912_01780.hammingNonzeroBlockSlice` ($Y_i$), and assemble the $k^2$ induced
   subgraphs `Papers.arxiv_1912_01780.dongVertexSet` ($X_{i_1} \cup Y_{i_2}$) and
   `Papers.arxiv_1912_01780.dongSubgraphFamily` ($\mathcal{A}$).
2. **Independence of slices and bipartiteness**: each slice $X_i$ and $Y_i$ is an independent set
   in `SimpleGraph.hammingGraph (Fin n) (ZMod k)`, so every induced subgraph on
   `dongVertexSet F i₁ i₂` (and every induced subgraph on a subset thereof) is bipartite.
3. **Unique zero-block index and maximum degree bound**: any vertex $v \in X$ adjacent to a vertex
   in $Y$ vanishes on a unique block `j(v)` (`Papers.arxiv_1912_01780.hammingZeroBlockIndex`) when
   `F` is pairwise disjoint; each vertex in $Y$ has at most `q` neighbors in $X$, each vertex in
   $X_{i_1}$ has at most $\max_j |F_j|$ neighbors in $Y_{i_2}$, and hence the induced subgraph on
   `dongVertexSet F i₁ i₂` has maximum degree at most
   $\max\{\max_j |F_j|, q\} \le \lceil\sqrt{n}\rceil$
   when $|q - \sqrt{n}| < 1$ and $||F_j| - \sqrt{n}| < 1$.
4. **Modulo-`k` cardinality congruence, pigeonhole slice selection, and main upper bound**: for any
   pairwise-disjoint covering `F` by nonempty blocks and `n ≥ 1`, `#X = k^n - ∏_j (k^{|F_j|} - 1)`
   satisfies `(#X : ℤ) ≡ (-1)^(q + 1) [ZMOD k]`; when `k ≥ 2`, `k` does not divide `#X`, so
   choosing slices of maximum cardinality yields `#(X_{i_1} ∪ Y_{i_2}) > k^{n-1} = \alpha(H(n, k))`
   and establishes `f(H(n, k)) ≤ ⌈√n⌉` across `ZMod k`, uniform `Fin k`, and general finite
   Hamming graphs, together with an explicit witness on $H(4, 3)$ and boundary witnesses at the
   degenerate `k = 1` case.

## Main declarations

* `Papers.arxiv_1912_01780.hammingZeroBlockSet`,
  `Papers.arxiv_1912_01780.hammingNonzeroBlockSet`,
  `Papers.arxiv_1912_01780.hammingZeroBlockSlice`,
  `Papers.arxiv_1912_01780.hammingNonzeroBlockSlice`,
  `Papers.arxiv_1912_01780.dongVertexSet`,
  `Papers.arxiv_1912_01780.dongSubgraphFamily`,
  `Papers.arxiv_1912_01780.ncard_dongSubgraphFamily_le`.
* `Papers.arxiv_1912_01780.isIndepSet_hammingZeroBlockSlice`,
  `Papers.arxiv_1912_01780.isIndepSet_hammingNonzeroBlockSlice`,
  `Papers.arxiv_1912_01780.isBipartite_induce_mono`,
  `Papers.arxiv_1912_01780.isBipartite_induce_dongVertexSet`.
* `Papers.arxiv_1912_01780.existsUnique_zero_block_of_adj_nonzero`,
  `Papers.arxiv_1912_01780.hammingZeroBlockIndex`,
  `Papers.arxiv_1912_01780.hammingZeroBlockIndex_spec`,
  `Papers.arxiv_1912_01780.hammingZeroBlockIndex_eq_iff`,
  `Papers.arxiv_1912_01780.eq_of_adj_hammingNonzeroBlockSet_of_hammingZeroBlockIndex_eq`,
  `Papers.arxiv_1912_01780.card_neighborFinset_inter_hammingZeroBlockSet_le`,
  `Papers.arxiv_1912_01780.exists_coord_mem_block_of_adj_slices`,
  `Papers.arxiv_1912_01780.card_neighborFinset_inter_hammingNonzeroBlockSlice_le`,
  `Papers.arxiv_1912_01780.maxDegree_induce_dongVertexSet_le_max`,
  `Papers.arxiv_1912_01780.maxDegree_induce_dongVertexSet_le_ceil_sqrt`,
  `Papers.arxiv_1912_01780.maxDegree_induce_dongVertexSet_sqrtBlock_le_ceil_sqrt`.
* `Papers.arxiv_1912_01780.card_hammingNonzeroBlockSet`,
  `Papers.arxiv_1912_01780.card_hammingZeroBlockSet`,
  `Papers.arxiv_1912_01780.card_hammingZeroBlockSet_modEq`,
  `Papers.arxiv_1912_01780.card_hammingZeroBlockSet_sqrtBlock_modEq`,
  `Papers.arxiv_1912_01780.not_dvd_card_hammingZeroBlockSet`,
  `Papers.arxiv_1912_01780.not_dvd_card_hammingZeroBlockSet_sqrtBlock`,
  `Papers.arxiv_1912_01780.exists_indepNum_lt_card_dongVertexSet`,
  `Papers.arxiv_1912_01780.exists_indepNum_lt_card_dongVertexSet_sqrtBlock`.
* `Papers.arxiv_1912_01780.exists_bipartite_induce_uniformHammingGraph_le_ceil_sqrt`,
  `Papers.arxiv_1912_01780.exists_succ_indepNum_bipartite_induce_uniformHammingGraph`,
  `Papers.arxiv_1912_01780.minInducedMaxDegree_uniformHammingGraph_le_ceil_sqrt`,
  `Papers.arxiv_1912_01780.exists_bipartite_induce_hammingGraph_zmod_le_ceil_sqrt`,
  `Papers.arxiv_1912_01780.exists_succ_indepNum_bipartite_induce_hammingGraph_zmod`,
  `Papers.arxiv_1912_01780.minInducedMaxDegree_hammingGraph_zmod_le_ceil_sqrt`,
  `Papers.arxiv_1912_01780.exists_bipartite_induce_hammingGraph_le_ceil_sqrt`,
  `Papers.arxiv_1912_01780.exists_succ_indepNum_bipartite_induce_hammingGraph`,
  `Papers.arxiv_1912_01780.minInducedMaxDegree_hammingGraph_le_ceil_sqrt`,
  `Papers.arxiv_1912_01780.exists_bipartite_induce_uniformHammingGraph_four_three`.
* `Papers.arxiv_1912_01780.dvd_card_hammingZeroBlockSet_one`,
  `Papers.arxiv_1912_01780.not_exists_indepNum_lt_card_dongVertexSet_one`,
  `Papers.arxiv_1912_01780.not_exists_induce_uniformHammingGraph_one_indepNum_lt_card`,
  `Papers.arxiv_1912_01780.not_exists_induce_hammingGraph_zmod_one_indepNum_lt_card`.

## Source correspondence

* Dingding Dong, *On Induced Subgraphs of the Hamming Graph* (`arXiv:1912.01780v3`, `main.tex`):
  * Section 3, Definition 3.1 (eqs. (1)–(2)):
    `Papers.arxiv_1912_01780.hammingZeroBlockSet`,
    `Papers.arxiv_1912_01780.hammingNonzeroBlockSet`,
    `Papers.arxiv_1912_01780.disjoint_hammingZeroBlockSet_hammingNonzeroBlockSet`,
    `Papers.arxiv_1912_01780.hammingZeroBlockSet_union_hammingNonzeroBlockSet`,
    `Papers.arxiv_1912_01780.card_hammingZeroBlockSet_add_card_hammingNonzeroBlockSet`.
  * Section 3, Definition 3.2 (eqs. (3)–(5)):
    `Papers.arxiv_1912_01780.hammingZeroBlockSlice`,
    `Papers.arxiv_1912_01780.hammingNonzeroBlockSlice`,
    `Papers.arxiv_1912_01780.dongVertexSet`,
    `Papers.arxiv_1912_01780.dongSubgraphFamily`,
    `Papers.arxiv_1912_01780.ncard_dongSubgraphFamily_le`.
  * Section 4, Proposition 4.1:
    `Papers.arxiv_1912_01780.isIndepSet_hammingZeroBlockSlice`,
    `Papers.arxiv_1912_01780.isIndepSet_hammingNonzeroBlockSlice`,
    `Papers.arxiv_1912_01780.isBipartite_induce_dongVertexSet`.
  * Section 4.1, Definition 4.2 (`j(v)` uniqueness and definition):
    `Papers.arxiv_1912_01780.existsUnique_zero_block_of_adj_nonzero`,
    `Papers.arxiv_1912_01780.hammingZeroBlockIndex`,
    `Papers.arxiv_1912_01780.hammingZeroBlockIndex_spec`,
    `Papers.arxiv_1912_01780.hammingZeroBlockIndex_eq_iff`.
  * Section 4.1, Proposition 4.3:
    `Papers.arxiv_1912_01780.eq_of_adj_hammingNonzeroBlockSet_of_hammingZeroBlockIndex_eq`,
    `Papers.arxiv_1912_01780.card_neighborFinset_inter_hammingZeroBlockSet_le`.
  * Section 4.1, Proposition 4.4:
    `Papers.arxiv_1912_01780.exists_coord_mem_block_of_adj_slices`,
    `Papers.arxiv_1912_01780.card_neighborFinset_inter_hammingNonzeroBlockSlice_le`.
  * Section 4.1, Proposition 4.5 (eq. (6)):
    `Papers.arxiv_1912_01780.maxDegree_induce_dongVertexSet_le_max`,
    `Papers.arxiv_1912_01780.maxDegree_induce_dongVertexSet_le_ceil_sqrt`,
    `Papers.arxiv_1912_01780.maxDegree_induce_dongVertexSet_sqrtBlock_le_ceil_sqrt`.
  * Section 4.2, Lemma 4.6:
    `Papers.arxiv_1912_01780.card_hammingNonzeroBlockSet`,
    `Papers.arxiv_1912_01780.card_hammingZeroBlockSet`,
    `Papers.arxiv_1912_01780.card_hammingZeroBlockSet_modEq`,
    `Papers.arxiv_1912_01780.card_hammingZeroBlockSet_sqrtBlock_modEq`,
    `Papers.arxiv_1912_01780.not_dvd_card_hammingZeroBlockSet`,
    `Papers.arxiv_1912_01780.not_dvd_card_hammingZeroBlockSet_sqrtBlock`,
    `Papers.arxiv_1912_01780.dvd_card_hammingZeroBlockSet_one`.
  * Section 4.2, Proposition 4.7:
    `Papers.arxiv_1912_01780.exists_indepNum_lt_card_dongVertexSet`,
    `Papers.arxiv_1912_01780.exists_indepNum_lt_card_dongVertexSet_sqrtBlock`,
    `Papers.arxiv_1912_01780.not_exists_indepNum_lt_card_dongVertexSet_one`.
  * Section 1, Theorem 1.2:
    `Papers.arxiv_1912_01780.exists_bipartite_induce_uniformHammingGraph_le_ceil_sqrt`,
    `Papers.arxiv_1912_01780.exists_succ_indepNum_bipartite_induce_uniformHammingGraph`,
    `Papers.arxiv_1912_01780.minInducedMaxDegree_uniformHammingGraph_le_ceil_sqrt`,
    `Papers.arxiv_1912_01780.exists_bipartite_induce_hammingGraph_zmod_le_ceil_sqrt`,
    `Papers.arxiv_1912_01780.exists_succ_indepNum_bipartite_induce_hammingGraph_zmod`,
    `Papers.arxiv_1912_01780.minInducedMaxDegree_hammingGraph_zmod_le_ceil_sqrt`,
    `Papers.arxiv_1912_01780.exists_bipartite_induce_hammingGraph_le_ceil_sqrt`,
    `Papers.arxiv_1912_01780.exists_succ_indepNum_bipartite_induce_hammingGraph`,
    `Papers.arxiv_1912_01780.minInducedMaxDegree_hammingGraph_le_ceil_sqrt`,
    `Papers.arxiv_1912_01780.not_exists_induce_uniformHammingGraph_one_indepNum_lt_card`,
    `Papers.arxiv_1912_01780.not_exists_induce_hammingGraph_zmod_one_indepNum_lt_card`.

## Formalization notes

* In `main.tex`, Theorem 1.2 (lines 95–97), Lemma 4.6 (lines 202–204), and Proposition 4.7
  (lines 210–212) state $k, n \ge 1$. At the trivial alphabet size $k = 1$ (with $n \ge 1$):
  1. While $|X| \equiv (-1)^{q+1} \pmod{1}$ holds
     (`Papers.arxiv_1912_01780.card_hammingZeroBlockSet_modEq`), the deduction that $|X|$ is not
     divisible by $k$ requires $k \ge 2$ since $1 \mid |X|$ always holds
     (`Papers.arxiv_1912_01780.dvd_card_hammingZeroBlockSet_one`).
  2. $H(n, 1)$ has a single vertex and independence number $\alpha(H(n, 1)) = 1$, so no induced
     subgraph has strictly more than $\alpha(H(n, 1))$ vertices
     (`Papers.arxiv_1912_01780.not_exists_indepNum_lt_card_dongVertexSet_one`,
     `Papers.arxiv_1912_01780.not_exists_induce_uniformHammingGraph_one_indepNum_lt_card`,
     `Papers.arxiv_1912_01780.not_exists_induce_hammingGraph_zmod_one_indepNum_lt_card`), and the
     family of $(\alpha(H(n, 1)) + 1)$-vertex induced subgraphs defining $f(H(n, 1))$ is empty.
  All results valid for $k \ge 1$ (constructions, bipartiteness, degree bounds, and modulo-$k$
  congruences) are proved under `[NeZero k]`, while non-divisibility, strict size $> \alpha$, and
  the main upper bound on $f(H(n, k))$ are proved under the sharp hypothesis `hk : 2 ≤ k`
  (or `[Nontrivial α]`).
-/

public section

open Finset Function SimpleGraph

namespace Papers.arxiv_1912_01780

/-! ### 1. Zero-Block Partition, Coordinate-Sum Slices, and Induced Subgraph Family -/

section Construction

/-- For a family `F : Fin q → Finset (Fin n)` of coordinate blocks,
`hammingZeroBlockSet k F` ($X$) is the finset of words `v : Fin n → ZMod k` that vanish identically
on `F j` for at least one block index `j : Fin q`. -/
def hammingZeroBlockSet (k : ℕ) [NeZero k] {n q : ℕ}
    (F : Fin q → Finset (Fin n)) : Finset (Fin n → ZMod k) :=
  Finset.univ.filter fun v ↦ ∃ j : Fin q, ∀ ℓ ∈ F j, v ℓ = 0

/-- Definitional expansion of `Papers.arxiv_1912_01780.hammingZeroBlockSet`. -/
theorem hammingZeroBlockSet_def (k : ℕ) [NeZero k] {n q : ℕ}
    (F : Fin q → Finset (Fin n)) :
    hammingZeroBlockSet k F =
      Finset.univ.filter fun v ↦ ∃ j : Fin q, ∀ ℓ ∈ F j, v ℓ = 0 := by
  rfl

/-- Membership characterization for `Papers.arxiv_1912_01780.hammingZeroBlockSet`. -/
@[simp, grind =]
theorem mem_hammingZeroBlockSet {k : ℕ} [NeZero k] {n q : ℕ}
    {F : Fin q → Finset (Fin n)} {v : Fin n → ZMod k} :
    v ∈ hammingZeroBlockSet k F ↔ ∃ j : Fin q, ∀ ℓ ∈ F j, v ℓ = 0 := by
  simp [hammingZeroBlockSet]

/-- For a family `F : Fin q → Finset (Fin n)` of coordinate blocks,
`hammingNonzeroBlockSet k F` ($Y$) is the finset of words `v : Fin n → ZMod k` that do not vanish
identically on any block `F j`. -/
def hammingNonzeroBlockSet (k : ℕ) [NeZero k] {n q : ℕ}
    (F : Fin q → Finset (Fin n)) : Finset (Fin n → ZMod k) :=
  Finset.univ.filter fun v ↦ ∀ j : Fin q, ¬ ∀ ℓ ∈ F j, v ℓ = 0

/-- Definitional expansion of `Papers.arxiv_1912_01780.hammingNonzeroBlockSet`. -/
theorem hammingNonzeroBlockSet_def (k : ℕ) [NeZero k] {n q : ℕ}
    (F : Fin q → Finset (Fin n)) :
    hammingNonzeroBlockSet k F =
      Finset.univ.filter fun v ↦ ∀ j : Fin q, ¬ ∀ ℓ ∈ F j, v ℓ = 0 := by
  rfl

/-- Membership characterization for `Papers.arxiv_1912_01780.hammingNonzeroBlockSet`. -/
@[simp, grind =]
theorem mem_hammingNonzeroBlockSet {k : ℕ} [NeZero k] {n q : ℕ}
    {F : Fin q → Finset (Fin n)} {v : Fin n → ZMod k} :
    v ∈ hammingNonzeroBlockSet k F ↔ ∀ j : Fin q, ¬ ∀ ℓ ∈ F j, v ℓ = 0 := by
  simp [hammingNonzeroBlockSet]

/-- `hammingZeroBlockSet k F` and `hammingNonzeroBlockSet k F` are disjoint. -/
theorem disjoint_hammingZeroBlockSet_hammingNonzeroBlockSet (k : ℕ) [NeZero k] {n q : ℕ}
    (F : Fin q → Finset (Fin n)) :
    Disjoint (hammingZeroBlockSet k F) (hammingNonzeroBlockSet k F) := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  obtain ⟨j, hj⟩ := mem_hammingZeroBlockSet.mp hv₁
  exact mem_hammingNonzeroBlockSet.mp hv₂ j hj

/-- `hammingZeroBlockSet k F` and `hammingNonzeroBlockSet k F` cover `Finset.univ`. -/
@[simp]
theorem hammingZeroBlockSet_union_hammingNonzeroBlockSet (k : ℕ) [NeZero k] {n q : ℕ}
    (F : Fin q → Finset (Fin n)) :
    hammingZeroBlockSet k F ∪ hammingNonzeroBlockSet k F = Finset.univ := by
  ext v
  simp only [Finset.mem_union, mem_hammingZeroBlockSet, mem_hammingNonzeroBlockSet,
    Finset.mem_univ, iff_true]
  by_cases h : ∃ j : Fin q, ∀ ℓ ∈ F j, v ℓ = 0
  · exact Or.inl h
  · push Not at h
    exact Or.inr fun j hj ↦ by
      obtain ⟨ℓ, hℓ, hne⟩ := h j
      exact hne (hj ℓ hℓ)

/-- The cardinalities of `hammingZeroBlockSet k F` and `hammingNonzeroBlockSet k F` sum to
`k ^ n`. -/
theorem card_hammingZeroBlockSet_add_card_hammingNonzeroBlockSet (k : ℕ) [NeZero k] {n q : ℕ}
    (F : Fin q → Finset (Fin n)) :
    #(hammingZeroBlockSet k F) + #(hammingNonzeroBlockSet k F) = k ^ n := by
  rw [← Finset.card_union_of_disjoint
    (disjoint_hammingZeroBlockSet_hammingNonzeroBlockSet k F),
    hammingZeroBlockSet_union_hammingNonzeroBlockSet, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, ZMod.card]

/-- The `i`-th coordinate-sum slice $X_i$ of `Papers.arxiv_1912_01780.hammingZeroBlockSet`,
consisting of all words `v ∈ hammingZeroBlockSet k F` with `∑ ℓ, v ℓ = i`. -/
def hammingZeroBlockSlice {n q k : ℕ} [NeZero k]
    (F : Fin q → Finset (Fin n)) (i : ZMod k) : Finset (Fin n → ZMod k) :=
  (hammingZeroBlockSet k F).filter fun v ↦ ∑ ℓ : Fin n, v ℓ = i

/-- Definitional expansion of `Papers.arxiv_1912_01780.hammingZeroBlockSlice`. -/
theorem hammingZeroBlockSlice_def {n q k : ℕ} [NeZero k]
    (F : Fin q → Finset (Fin n)) (i : ZMod k) :
    hammingZeroBlockSlice F i =
      (hammingZeroBlockSet k F).filter fun v ↦ ∑ ℓ : Fin n, v ℓ = i := by
  rfl

/-- Membership characterization for `Papers.arxiv_1912_01780.hammingZeroBlockSlice`. -/
@[simp, grind =]
theorem mem_hammingZeroBlockSlice {n q k : ℕ} [NeZero k]
    {F : Fin q → Finset (Fin n)} {i : ZMod k} {v : Fin n → ZMod k} :
    v ∈ hammingZeroBlockSlice F i ↔
      v ∈ hammingZeroBlockSet k F ∧ ∑ ℓ : Fin n, v ℓ = i := by
  exact Finset.mem_filter

/-- Every coordinate-sum slice `hammingZeroBlockSlice F i` is contained in
`hammingZeroBlockSet k F`. -/
theorem hammingZeroBlockSlice_subset {n q k : ℕ} [NeZero k]
    (F : Fin q → Finset (Fin n)) (i : ZMod k) :
    hammingZeroBlockSlice F i ⊆ hammingZeroBlockSet k F := by
  exact Finset.filter_subset _ _

/-- Distinct coordinate-sum slices `hammingZeroBlockSlice F i` are pairwise disjoint. -/
theorem pairwise_disjoint_hammingZeroBlockSlice (k : ℕ) [NeZero k] {n q : ℕ}
    (F : Fin q → Finset (Fin n)) :
    Pairwise (Disjoint on hammingZeroBlockSlice (k := k) F) := by
  intro i₁ i₂ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro v hv₁ hv₂
  exact hne ((mem_hammingZeroBlockSlice.mp hv₁).2.symm.trans (mem_hammingZeroBlockSlice.mp hv₂).2)

/-- The union of `hammingZeroBlockSlice F i` over all `i : ZMod k` equals
`hammingZeroBlockSet k F`. -/
@[simp]
theorem biUnion_hammingZeroBlockSlice (k : ℕ) [NeZero k] {n q : ℕ}
    (F : Fin q → Finset (Fin n)) :
    Finset.univ.biUnion (hammingZeroBlockSlice (k := k) F) = hammingZeroBlockSet k F := by
  ext v
  simp [hammingZeroBlockSlice]

/-- The cardinalities of the slices `hammingZeroBlockSlice F i` sum to
`#(hammingZeroBlockSet k F)`. -/
theorem sum_card_hammingZeroBlockSlice (k : ℕ) [NeZero k] {n q : ℕ}
    (F : Fin q → Finset (Fin n)) :
    ∑ i : ZMod k, #(hammingZeroBlockSlice F i) = #(hammingZeroBlockSet k F) := by
  rw [← Finset.card_biUnion
    (fun i₁ _ i₂ _ hne ↦ pairwise_disjoint_hammingZeroBlockSlice k F hne),
    biUnion_hammingZeroBlockSlice]

/-- The `i`-th coordinate-sum slice $Y_i$ of `Papers.arxiv_1912_01780.hammingNonzeroBlockSet`,
consisting of all words `v ∈ hammingNonzeroBlockSet k F` with `∑ ℓ, v ℓ = i`. -/
def hammingNonzeroBlockSlice {n q k : ℕ} [NeZero k]
    (F : Fin q → Finset (Fin n)) (i : ZMod k) : Finset (Fin n → ZMod k) :=
  (hammingNonzeroBlockSet k F).filter fun v ↦ ∑ ℓ : Fin n, v ℓ = i

/-- Definitional expansion of `Papers.arxiv_1912_01780.hammingNonzeroBlockSlice`. -/
theorem hammingNonzeroBlockSlice_def {n q k : ℕ} [NeZero k]
    (F : Fin q → Finset (Fin n)) (i : ZMod k) :
    hammingNonzeroBlockSlice F i =
      (hammingNonzeroBlockSet k F).filter fun v ↦ ∑ ℓ : Fin n, v ℓ = i := by
  rfl

/-- Membership characterization for `Papers.arxiv_1912_01780.hammingNonzeroBlockSlice`. -/
@[simp, grind =]
theorem mem_hammingNonzeroBlockSlice {n q k : ℕ} [NeZero k]
    {F : Fin q → Finset (Fin n)} {i : ZMod k} {v : Fin n → ZMod k} :
    v ∈ hammingNonzeroBlockSlice F i ↔
      v ∈ hammingNonzeroBlockSet k F ∧ ∑ ℓ : Fin n, v ℓ = i := by
  exact Finset.mem_filter

/-- Every coordinate-sum slice `hammingNonzeroBlockSlice F i` is contained in
`hammingNonzeroBlockSet k F`. -/
theorem hammingNonzeroBlockSlice_subset {n q k : ℕ} [NeZero k]
    (F : Fin q → Finset (Fin n)) (i : ZMod k) :
    hammingNonzeroBlockSlice F i ⊆ hammingNonzeroBlockSet k F := by
  exact Finset.filter_subset _ _

/-- Distinct coordinate-sum slices `hammingNonzeroBlockSlice F i` are pairwise disjoint. -/
theorem pairwise_disjoint_hammingNonzeroBlockSlice (k : ℕ) [NeZero k] {n q : ℕ}
    (F : Fin q → Finset (Fin n)) :
    Pairwise (Disjoint on hammingNonzeroBlockSlice (k := k) F) := by
  intro i₁ i₂ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro v hv₁ hv₂
  exact hne
    ((mem_hammingNonzeroBlockSlice.mp hv₁).2.symm.trans (mem_hammingNonzeroBlockSlice.mp hv₂).2)

/-- The union of `hammingNonzeroBlockSlice F i` over all `i : ZMod k` equals
`hammingNonzeroBlockSet k F`. -/
@[simp]
theorem biUnion_hammingNonzeroBlockSlice (k : ℕ) [NeZero k] {n q : ℕ}
    (F : Fin q → Finset (Fin n)) :
    Finset.univ.biUnion (hammingNonzeroBlockSlice (k := k) F) = hammingNonzeroBlockSet k F := by
  ext v
  simp [hammingNonzeroBlockSlice]

/-- The cardinalities of the slices `hammingNonzeroBlockSlice F i` sum to
`#(hammingNonzeroBlockSet k F)`. -/
theorem sum_card_hammingNonzeroBlockSlice (k : ℕ) [NeZero k] {n q : ℕ}
    (F : Fin q → Finset (Fin n)) :
    ∑ i : ZMod k, #(hammingNonzeroBlockSlice F i) = #(hammingNonzeroBlockSet k F) := by
  rw [← Finset.card_biUnion
    (fun i₁ _ i₂ _ hne ↦ pairwise_disjoint_hammingNonzeroBlockSlice k F hne),
    biUnion_hammingNonzeroBlockSlice]

/-- Any zero-block slice `hammingZeroBlockSlice F i₁` and any nonzero-block slice
`hammingNonzeroBlockSlice F i₂` are disjoint. -/
theorem disjoint_hammingZeroBlockSlice_hammingNonzeroBlockSlice {n q k : ℕ} [NeZero k]
    (F : Fin q → Finset (Fin n)) (i₁ i₂ : ZMod k) :
    Disjoint (hammingZeroBlockSlice F i₁) (hammingNonzeroBlockSlice F i₂) :=
  Finset.disjoint_of_subset_left (hammingZeroBlockSlice_subset F i₁)
    (Finset.disjoint_of_subset_right (hammingNonzeroBlockSlice_subset F i₂)
      (disjoint_hammingZeroBlockSet_hammingNonzeroBlockSet k F))

/-- Cardinality of the disjoint union `hammingZeroBlockSlice F i₁ ∪ hammingNonzeroBlockSlice F i₂`.
-/
theorem card_hammingZeroBlockSlice_union_hammingNonzeroBlockSlice {n q k : ℕ} [NeZero k]
    (F : Fin q → Finset (Fin n)) (i₁ i₂ : ZMod k) :
    #(hammingZeroBlockSlice F i₁ ∪ hammingNonzeroBlockSlice F i₂) =
      #(hammingZeroBlockSlice F i₁) + #(hammingNonzeroBlockSlice F i₂) :=
  Finset.card_union_of_disjoint
    (disjoint_hammingZeroBlockSlice_hammingNonzeroBlockSlice F i₁ i₂)

/-- The Dong vertex subset $X_{i_1} \cup Y_{i_2}$ of `Fin n → ZMod k` associated with a block
family `F` and residue pair `(i₁, i₂) : ZMod k × ZMod k`. -/
def dongVertexSet {n q k : ℕ} [NeZero k]
    (F : Fin q → Finset (Fin n)) (i₁ i₂ : ZMod k) : Finset (Fin n → ZMod k) :=
  hammingZeroBlockSlice F i₁ ∪ hammingNonzeroBlockSlice F i₂

/-- Definitional expansion of `Papers.arxiv_1912_01780.dongVertexSet`. -/
theorem dongVertexSet_def {n q k : ℕ} [NeZero k]
    (F : Fin q → Finset (Fin n)) (i₁ i₂ : ZMod k) :
    dongVertexSet F i₁ i₂ = hammingZeroBlockSlice F i₁ ∪ hammingNonzeroBlockSlice F i₂ := by
  rfl

/-- Membership characterization for `Papers.arxiv_1912_01780.dongVertexSet`. -/
@[simp, grind =]
theorem mem_dongVertexSet {n q k : ℕ} [NeZero k]
    {F : Fin q → Finset (Fin n)} {i₁ i₂ : ZMod k} {v : Fin n → ZMod k} :
    v ∈ dongVertexSet F i₁ i₂ ↔
      v ∈ hammingZeroBlockSlice F i₁ ∨ v ∈ hammingNonzeroBlockSlice F i₂ := by
  exact Finset.mem_union

/-- Exact cardinality `#(dongVertexSet F i₁ i₂) = #X_{i₁} + #Y_{i₂}`. -/
theorem card_dongVertexSet {n q k : ℕ} [NeZero k]
    (F : Fin q → Finset (Fin n)) (i₁ i₂ : ZMod k) :
    #(dongVertexSet F i₁ i₂) =
      #(hammingZeroBlockSlice F i₁) + #(hammingNonzeroBlockSlice F i₂) := by
  exact card_hammingZeroBlockSlice_union_hammingNonzeroBlockSlice F i₁ i₂

/-- The family $\mathcal{A} = \{H(n, k)[X_{i_1} \cup Y_{i_2}] : i_1, i_2 \in \mathbb{Z}_k\}$ of at
most $k^2$ induced subgraphs of `hammingGraph (Fin n) (ZMod k)`. -/
def dongSubgraphFamily {n q k : ℕ} [NeZero k]
    (F : Fin q → Finset (Fin n)) : Set ((hammingGraph (Fin n) (ZMod k)).Subgraph) :=
  Set.range fun p : ZMod k × ZMod k ↦
    (⊤ : (hammingGraph (Fin n) (ZMod k)).Subgraph).induce
      (dongVertexSet F p.1 p.2 : Set (Fin n → ZMod k))

/-- Definitional expansion of `Papers.arxiv_1912_01780.dongSubgraphFamily`. -/
theorem dongSubgraphFamily_def {n q k : ℕ} [NeZero k]
    (F : Fin q → Finset (Fin n)) :
    dongSubgraphFamily (k := k) F =
      Set.range fun p : ZMod k × ZMod k ↦
        (⊤ : (hammingGraph (Fin n) (ZMod k)).Subgraph).induce
          (dongVertexSet F p.1 p.2 : Set (Fin n → ZMod k)) := by
  rfl

/-- Membership characterization for `Papers.arxiv_1912_01780.dongSubgraphFamily`. -/
@[simp, grind =]
theorem mem_dongSubgraphFamily {n q k : ℕ} [NeZero k]
    {F : Fin q → Finset (Fin n)} {H : (hammingGraph (Fin n) (ZMod k)).Subgraph} :
    H ∈ dongSubgraphFamily F ↔
      ∃ i₁ i₂ : ZMod k,
        H = (⊤ : (hammingGraph (Fin n) (ZMod k)).Subgraph).induce
          (dongVertexSet F i₁ i₂ : Set (Fin n → ZMod k)) := by
  simp only [dongSubgraphFamily, Set.mem_range, Prod.exists, eq_comm]

/-- `Papers.arxiv_1912_01780.dongSubgraphFamily` is finite. -/
theorem finite_dongSubgraphFamily {n q k : ℕ} [NeZero k]
    (F : Fin q → Finset (Fin n)) :
    (dongSubgraphFamily (k := k) F).Finite := by
  exact Set.finite_range _

/-- `Papers.arxiv_1912_01780.dongSubgraphFamily` contains at most `k ^ 2` induced subgraphs. -/
theorem ncard_dongSubgraphFamily_le {n q k : ℕ} [NeZero k]
    (F : Fin q → Finset (Fin n)) :
    (dongSubgraphFamily (k := k) F).ncard ≤ k ^ 2 := by
  rw [dongSubgraphFamily_def, ← Set.image_univ]
  calc
    (Set.image _ (Set.univ : Set (ZMod k × ZMod k))).ncard
      ≤ (Set.univ : Set (ZMod k × ZMod k)).ncard := Set.ncard_image_le Set.finite_univ
    _ = Nat.card (ZMod k × ZMod k) := Set.ncard_univ _
    _ = k ^ 2 := by simp [Nat.card_eq_fintype_card, ZMod.card, sq]

end Construction

/-! ### 2. Independence of Slices and Bipartiteness -/

section Bipartiteness

private lemma isIndepSet_of_sum_eq {n k : ℕ} {s : Set (Fin n → ZMod k)} {i : ZMod k}
    (hs : ∀ v ∈ s, ∑ ℓ : Fin n, v ℓ = i) :
    (hammingGraph (Fin n) (ZMod k)).IsIndepSet s := by
  intro u hu v hv _ hadj
  obtain ⟨ℓ₀, hne, heq⟩ := hammingGraph_adj.mp hadj
  have hsum_u : u ℓ₀ + ∑ ℓ ∈ Finset.univ.erase ℓ₀, u ℓ = i := by
    rw [Finset.add_sum_erase Finset.univ u (Finset.mem_univ ℓ₀)]
    exact hs u hu
  have hsum_v : v ℓ₀ + ∑ ℓ ∈ Finset.univ.erase ℓ₀, v ℓ = i := by
    rw [Finset.add_sum_erase Finset.univ v (Finset.mem_univ ℓ₀)]
    exact hs v hv
  have hrem : ∑ ℓ ∈ Finset.univ.erase ℓ₀, u ℓ = ∑ ℓ ∈ Finset.univ.erase ℓ₀, v ℓ :=
    Finset.sum_congr rfl fun ℓ hℓ ↦ heq ℓ (Finset.ne_of_mem_erase hℓ)
  rw [hrem] at hsum_u
  exact hne (add_right_cancel (hsum_u.trans hsum_v.symm))

/-- Every zero-block coordinate-sum slice `hammingZeroBlockSlice F i` is an independent set in
`hammingGraph (Fin n) (ZMod k)`. -/
theorem isIndepSet_hammingZeroBlockSlice {n q k : ℕ} [NeZero k]
    (F : Fin q → Finset (Fin n)) (i : ZMod k) :
    (hammingGraph (Fin n) (ZMod k)).IsIndepSet
      (hammingZeroBlockSlice F i : Set (Fin n → ZMod k)) :=
  isIndepSet_of_sum_eq fun _ hv ↦ (mem_hammingZeroBlockSlice.mp hv).2

/-- Every nonzero-block coordinate-sum slice `hammingNonzeroBlockSlice F i` is an independent set
in `hammingGraph (Fin n) (ZMod k)`. -/
theorem isIndepSet_hammingNonzeroBlockSlice {n q k : ℕ} [NeZero k]
    (F : Fin q → Finset (Fin n)) (i : ZMod k) :
    (hammingGraph (Fin n) (ZMod k)).IsIndepSet
      (hammingNonzeroBlockSlice F i : Set (Fin n → ZMod k)) :=
  isIndepSet_of_sum_eq fun _ hv ↦ (mem_hammingNonzeroBlockSlice.mp hv).2

/-- Any induced subgraph on a subset of the vertices of a bipartite induced subgraph is itself
bipartite. -/
theorem isBipartite_induce_mono {V : Type*} {G : SimpleGraph V} {s t : Set V}
    (hst : s ⊆ t) (h : (G.induce t).IsBipartite) :
    (G.induce s).IsBipartite :=
  let ⟨c⟩ := h
  ⟨Coloring.mk (fun x ↦ c ⟨x.1, hst x.2⟩) fun hadj ↦ c.valid hadj⟩

private lemma isBipartite_induce_union_of_isIndepSet {V : Type*} {G : SimpleGraph V}
    {s t : Set V} (hs : G.IsIndepSet s) (ht : G.IsIndepSet t) :
    (G.induce (s ∪ t)).IsBipartite := by
  classical
  refine ⟨Coloring.mk (fun x ↦ if (x : V) ∈ s then (0 : Fin 2) else 1) fun {x y} hadj hcol ↦ ?_⟩
  have hxy_ne : (x : V) ≠ (y : V) := fun h ↦ hadj.ne (Subtype.ext h)
  by_cases hxs : (x : V) ∈ s <;> by_cases hys : (y : V) ∈ s
  · exact hs hxs hys hxy_ne hadj
  · simp [hxs, hys] at hcol
  · simp [hxs, hys] at hcol
  · have hxt : (x : V) ∈ t := x.2.resolve_left hxs
    have hyt : (y : V) ∈ t := y.2.resolve_left hys
    exact ht hxt hyt hxy_ne hadj

/-- For every block family `F` and residue pair `(i₁, i₂)`, the subgraph of
`hammingGraph (Fin n) (ZMod k)` induced on `dongVertexSet F i₁ i₂` is bipartite. -/
theorem isBipartite_induce_dongVertexSet {n q k : ℕ} [NeZero k]
    (F : Fin q → Finset (Fin n)) (i₁ i₂ : ZMod k) :
    ((hammingGraph (Fin n) (ZMod k)).induce
      (dongVertexSet F i₁ i₂ : Set (Fin n → ZMod k))).IsBipartite := by
  rw [dongVertexSet_def, Finset.coe_union]
  exact isBipartite_induce_union_of_isIndepSet
    (isIndepSet_hammingZeroBlockSlice F i₁) (isIndepSet_hammingNonzeroBlockSlice F i₂)

end Bipartiteness

/-! ### 3. Unique Zero-Block Index and Maximum Degree Bound -/

section DegreeBound

/-- When the blocks of `F` are pairwise disjoint, every vertex `v ∈ hammingZeroBlockSet k F` that
has at least one neighbor in `hammingNonzeroBlockSet k F` vanishes on a unique block `F j`. -/
theorem existsUnique_zero_block_of_adj_nonzero {n q k : ℕ} [NeZero k]
    {F : Fin q → Finset (Fin n)} (hdisj : Pairwise (Disjoint on F))
    {v : Fin n → ZMod k} (hv : v ∈ hammingZeroBlockSet k F)
    (hadj : ∃ w ∈ hammingNonzeroBlockSet k F, (hammingGraph (Fin n) (ZMod k)).Adj v w) :
    ∃! j : Fin q, ∀ ℓ ∈ F j, v ℓ = 0 := by
  obtain ⟨j, hj⟩ := mem_hammingZeroBlockSet.mp hv
  refine ⟨j, hj, fun j' hj' ↦ ?_⟩
  by_contra hne
  obtain ⟨w, hw, hvw⟩ := hadj
  obtain ⟨ℓ₀, _, heq⟩ := hammingGraph_adj.mp hvw
  by_cases hℓ₀ : ℓ₀ ∈ F j'
  · have hnot : ℓ₀ ∉ F j := Finset.disjoint_left.mp (hdisj hne) hℓ₀
    refine mem_hammingNonzeroBlockSet.mp hw j fun ℓ hℓ ↦ ?_
    have hℓ_ne : ℓ ≠ ℓ₀ := fun h ↦ hnot (h ▸ hℓ)
    exact (heq ℓ hℓ_ne).symm.trans (hj ℓ hℓ)
  · refine mem_hammingNonzeroBlockSet.mp hw j' fun ℓ hℓ ↦ ?_
    have hℓ_ne : ℓ ≠ ℓ₀ := fun h ↦ hℓ₀ (h ▸ hℓ)
    exact (heq ℓ hℓ_ne).symm.trans (hj' ℓ hℓ)

/-- Selected block index `j(v) : Fin q` on which `v ∈ hammingZeroBlockSet k F` vanishes; when `F`
is pairwise disjoint and `v` has a neighbor in `hammingNonzeroBlockSet k F`, this block index is
unique (`Papers.arxiv_1912_01780.hammingZeroBlockIndex_eq_iff`). -/
noncomputable def hammingZeroBlockIndex {n q k : ℕ} [NeZero k]
    (F : Fin q → Finset (Fin n)) {v : Fin n → ZMod k}
    (hv : v ∈ hammingZeroBlockSet k F) : Fin q :=
  (mem_hammingZeroBlockSet.mp hv).choose

/-- Definitional expansion of `Papers.arxiv_1912_01780.hammingZeroBlockIndex`. -/
theorem hammingZeroBlockIndex_def {n q k : ℕ} [NeZero k]
    (F : Fin q → Finset (Fin n)) {v : Fin n → ZMod k}
    (hv : v ∈ hammingZeroBlockSet k F) :
    hammingZeroBlockIndex F hv = (mem_hammingZeroBlockSet.mp hv).choose := by
  rfl

/-- Every vertex `v ∈ hammingZeroBlockSet k F` vanishes identically on
`F (hammingZeroBlockIndex F hv)`. -/
theorem hammingZeroBlockIndex_spec {n q k : ℕ} [NeZero k]
    (F : Fin q → Finset (Fin n)) {v : Fin n → ZMod k}
    (hv : v ∈ hammingZeroBlockSet k F) :
    ∀ ℓ ∈ F (hammingZeroBlockIndex F hv), v ℓ = 0 := by
  exact (mem_hammingZeroBlockSet.mp hv).choose_spec

/-- Under pairwise disjointness of `F`, if `v ∈ hammingZeroBlockSet k F` is adjacent to some
vertex in `hammingNonzeroBlockSet k F`, then `hammingZeroBlockIndex F hv = j` holds if and only if
`v` vanishes identically on `F j`. -/
theorem hammingZeroBlockIndex_eq_iff {n q k : ℕ} [NeZero k]
    {F : Fin q → Finset (Fin n)} (hdisj : Pairwise (Disjoint on F))
    {v : Fin n → ZMod k} (hv : v ∈ hammingZeroBlockSet k F)
    (hadj : ∃ w ∈ hammingNonzeroBlockSet k F, (hammingGraph (Fin n) (ZMod k)).Adj v w)
    {j : Fin q} :
    hammingZeroBlockIndex F hv = j ↔ ∀ ℓ ∈ F j, v ℓ = 0 := by
  refine ⟨fun h ↦ h ▸ hammingZeroBlockIndex_spec F hv, fun hj ↦ ?_⟩
  obtain ⟨j₀, _, huniq⟩ := existsUnique_zero_block_of_adj_nonzero hdisj hv hadj
  exact (huniq _ (hammingZeroBlockIndex_spec F hv)).trans (huniq j hj).symm

/-- For a fixed `v₂ ∈ hammingNonzeroBlockSet k F`, any two neighbors `v₁, v₁'` of `v₂` in
`hammingZeroBlockSet k F` with the same `hammingZeroBlockIndex` are equal. -/
theorem eq_of_adj_hammingNonzeroBlockSet_of_hammingZeroBlockIndex_eq {n q k : ℕ} [NeZero k]
    {F : Fin q → Finset (Fin n)} {v₂ v₁ v₁' : Fin n → ZMod k}
    (hv₂ : v₂ ∈ hammingNonzeroBlockSet k F)
    (hv₁ : v₁ ∈ hammingZeroBlockSet k F) (hv₁' : v₁' ∈ hammingZeroBlockSet k F)
    (hadj : (hammingGraph (Fin n) (ZMod k)).Adj v₂ v₁)
    (hadj' : (hammingGraph (Fin n) (ZMod k)).Adj v₂ v₁')
    (hj : hammingZeroBlockIndex F hv₁ = hammingZeroBlockIndex F hv₁') :
    v₁ = v₁' := by
  let j := hammingZeroBlockIndex F hv₁
  have hv₁_zero : ∀ ℓ ∈ F j, v₁ ℓ = 0 := hammingZeroBlockIndex_spec F hv₁
  have hv₁'_zero : ∀ ℓ ∈ F j, v₁' ℓ = 0 := by
    change ∀ ℓ ∈ F (hammingZeroBlockIndex F hv₁), v₁' ℓ = 0
    rw [hj]
    exact hammingZeroBlockIndex_spec F hv₁'
  have hnot_zero : ¬ ∀ ℓ ∈ F j, v₂ ℓ = 0 := mem_hammingNonzeroBlockSet.mp hv₂ j
  push Not at hnot_zero
  obtain ⟨ℓ₀, hℓ₀_mem, hℓ₀_ne⟩ := hnot_zero
  obtain ⟨ℓ₁, _, heq₁⟩ := hammingGraph_adj.mp hadj
  obtain ⟨ℓ₂, _, heq₂⟩ := hammingGraph_adj.mp hadj'
  have hℓ₁_eq : ℓ₁ = ℓ₀ := by
    by_contra hne
    exact hℓ₀_ne ((heq₁ ℓ₀ (Ne.symm hne)).trans (hv₁_zero ℓ₀ hℓ₀_mem))
  have hℓ₂_eq : ℓ₂ = ℓ₀ := by
    by_contra hne
    exact hℓ₀_ne ((heq₂ ℓ₀ (Ne.symm hne)).trans (hv₁'_zero ℓ₀ hℓ₀_mem))
  rw [hℓ₁_eq] at heq₁
  rw [hℓ₂_eq] at heq₂
  ext ℓ
  by_cases hℓ : ℓ = ℓ₀
  · rw [hℓ]
    exact (hv₁_zero ℓ₀ hℓ₀_mem).trans (hv₁'_zero ℓ₀ hℓ₀_mem).symm
  · exact (heq₁ ℓ hℓ).symm.trans (heq₂ ℓ hℓ)

/-- Every vertex `v₂ ∈ hammingNonzeroBlockSet k F` has at most `q` neighbors in
`hammingZeroBlockSet k F`. -/
theorem card_neighborFinset_inter_hammingZeroBlockSet_le {n q k : ℕ} [NeZero k]
    (F : Fin q → Finset (Fin n)) {v₂ : Fin n → ZMod k}
    (hv₂ : v₂ ∈ hammingNonzeroBlockSet k F) :
    #((hammingGraph (Fin n) (ZMod k)).neighborFinset v₂ ∩ hammingZeroBlockSet k F) ≤ q := by
  let S := (hammingGraph (Fin n) (ZMod k)).neighborFinset v₂ ∩ hammingZeroBlockSet k F
  let φ : S → Fin q := fun u ↦ hammingZeroBlockIndex F (Finset.mem_inter.mp u.2).2
  have hinj : Function.Injective φ := by
    intro u₁ u₂ hφ
    obtain ⟨hadj₁, hu₁⟩ := Finset.mem_inter.mp u₁.2
    obtain ⟨hadj₂, hu₂⟩ := Finset.mem_inter.mp u₂.2
    exact Subtype.ext (eq_of_adj_hammingNonzeroBlockSet_of_hammingZeroBlockIndex_eq hv₂ hu₁ hu₂
      ((mem_neighborFinset _ _ _).mp hadj₁) ((mem_neighborFinset _ _ _).mp hadj₂) hφ)
  calc
    #S = Fintype.card S := (Fintype.card_coe S).symm
    _ ≤ Fintype.card (Fin q) := Fintype.card_le_of_injective φ hinj
    _ = q := Fintype.card_fin q

/-- If `v₁ ∈ hammingZeroBlockSlice F i₁` and `v₂ ∈ hammingNonzeroBlockSlice F i₂` are adjacent in
`hammingGraph (Fin n) (ZMod k)`, then they differ at a coordinate `ℓ₀` in
`F (hammingZeroBlockIndex F ...)` where `v₁ ℓ₀ = 0`, `v₂ ℓ₀ = i₂ - i₁`, and `v₁` agrees with `v₂`
outside `ℓ₀`. -/
theorem exists_coord_mem_block_of_adj_slices {n q k : ℕ} [NeZero k]
    {F : Fin q → Finset (Fin n)} {i₁ i₂ : ZMod k} {v₁ v₂ : Fin n → ZMod k}
    (hv₁ : v₁ ∈ hammingZeroBlockSlice F i₁)
    (hv₂ : v₂ ∈ hammingNonzeroBlockSlice F i₂)
    (hadj : (hammingGraph (Fin n) (ZMod k)).Adj v₁ v₂) :
    ∃ ℓ₀ ∈ F (hammingZeroBlockIndex F (hammingZeroBlockSlice_subset F i₁ hv₁)),
      v₁ ℓ₀ = 0 ∧ v₂ ℓ₀ = i₂ - i₁ ∧ ∀ ℓ : Fin n, ℓ ≠ ℓ₀ → v₁ ℓ = v₂ ℓ := by
  let hv₁_zero := hammingZeroBlockSlice_subset F i₁ hv₁
  let j := hammingZeroBlockIndex F hv₁_zero
  have hv₁_blk : ∀ ℓ ∈ F j, v₁ ℓ = 0 := hammingZeroBlockIndex_spec F hv₁_zero
  have hv₂_nzero : ¬ ∀ ℓ ∈ F j, v₂ ℓ = 0 :=
    mem_hammingNonzeroBlockSet.mp (hammingNonzeroBlockSlice_subset F i₂ hv₂) j
  push Not at hv₂_nzero
  obtain ⟨ℓ₀, hℓ₀_mem, hℓ₀_ne⟩ := hv₂_nzero
  obtain ⟨ℓ₁, _, heq⟩ := hammingGraph_adj.mp hadj
  have hℓ₁_eq : ℓ₁ = ℓ₀ := by
    by_contra hne
    exact hℓ₀_ne ((heq ℓ₀ (Ne.symm hne)).symm.trans (hv₁_blk ℓ₀ hℓ₀_mem))
  rw [hℓ₁_eq] at heq
  have hv₁_ℓ₀ : v₁ ℓ₀ = 0 := hv₁_blk ℓ₀ hℓ₀_mem
  refine ⟨ℓ₀, hℓ₀_mem, hv₁_ℓ₀, ?_, heq⟩
  have hsum₁ : ∑ ℓ : Fin n, v₁ ℓ = i₁ := (mem_hammingZeroBlockSlice.mp hv₁).2
  have hsum₂ : ∑ ℓ : Fin n, v₂ ℓ = i₂ := (mem_hammingNonzeroBlockSlice.mp hv₂).2
  have hdiff : i₂ - i₁ = ∑ ℓ : Fin n, (v₂ ℓ - v₁ ℓ) := by
    rw [Finset.sum_sub_distrib, hsum₂, hsum₁]
  have herase : ∑ ℓ ∈ Finset.univ.erase ℓ₀, (v₂ ℓ - v₁ ℓ) = 0 :=
    Finset.sum_eq_zero fun ℓ hℓ ↦ sub_eq_zero.mpr (heq ℓ (Finset.ne_of_mem_erase hℓ)).symm
  rw [hdiff, ← Finset.add_sum_erase Finset.univ (fun ℓ ↦ v₂ ℓ - v₁ ℓ) (Finset.mem_univ ℓ₀),
    herase, add_zero, hv₁_ℓ₀, sub_zero]

/-- Every vertex `v₁ ∈ hammingZeroBlockSlice F i₁` has at most `Finset.univ.sup fun j ↦ #(F j)`
neighbors in `hammingNonzeroBlockSlice F i₂`. -/
theorem card_neighborFinset_inter_hammingNonzeroBlockSlice_le {n q k : ℕ} [NeZero k]
    (F : Fin q → Finset (Fin n)) {i₁ : ZMod k} {v₁ : Fin n → ZMod k}
    (hv₁ : v₁ ∈ hammingZeroBlockSlice F i₁) (i₂ : ZMod k) :
    #((hammingGraph (Fin n) (ZMod k)).neighborFinset v₁ ∩ hammingNonzeroBlockSlice F i₂) ≤
      Finset.univ.sup fun j ↦ #(F j) := by
  let hv₁_zero := hammingZeroBlockSlice_subset F i₁ hv₁
  let j := hammingZeroBlockIndex F hv₁_zero
  have hsub :
      (hammingGraph (Fin n) (ZMod k)).neighborFinset v₁ ∩ hammingNonzeroBlockSlice F i₂ ⊆
        (F j).image (fun ℓ₀ ↦ Function.update v₁ ℓ₀ (i₂ - i₁)) := by
    intro v₂ hv₂_mem
    obtain ⟨hadj, hv₂⟩ := Finset.mem_inter.mp hv₂_mem
    obtain ⟨ℓ₀, hℓ₀_mem, _, hv₂_ℓ₀, heq⟩ :=
      exists_coord_mem_block_of_adj_slices hv₁ hv₂ ((mem_neighborFinset _ _ _).mp hadj)
    refine Finset.mem_image.mpr ⟨ℓ₀, hℓ₀_mem, ?_⟩
    ext ℓ
    by_cases hℓ : ℓ = ℓ₀
    · subst hℓ
      simp [hv₂_ℓ₀]
    · simp [hℓ, heq ℓ hℓ]
  calc
    #((hammingGraph (Fin n) (ZMod k)).neighborFinset v₁ ∩ hammingNonzeroBlockSlice F i₂)
      ≤ #((F j).image (fun ℓ₀ ↦ Function.update v₁ ℓ₀ (i₂ - i₁))) := Finset.card_le_card hsub
    _ ≤ #(F j) := Finset.card_image_le
    _ ≤ Finset.univ.sup fun j' ↦ #(F j') :=
        Finset.le_sup (f := fun j' ↦ #(F j')) (Finset.mem_univ j)

private lemma degree_induce_le_card_neighborFinset_inter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V) (u : W) :
    (G.induce (W : Set V)).degree u ≤ #(G.neighborFinset u.1 ∩ W) := by
  rw [← card_neighborFinset_eq_degree]
  have hsub : ((G.induce (W : Set V)).neighborFinset u).map (Function.Embedding.subtype _) ⊆
      G.neighborFinset u.1 ∩ W := by
    intro w hw
    obtain ⟨w', hw', rfl⟩ := Finset.mem_map.mp hw
    have hw'_adj : G.Adj u.1 w'.1 := (mem_neighborFinset (G.induce (W : Set V)) u w').mp hw'
    exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G u.1 w'.1).mpr hw'_adj, w'.2⟩
  simpa using Finset.card_le_card hsub

/-- For any block family `F : Fin q → Finset (Fin n)` and residue pair `(i₁, i₂)`, the subgraph of
`hammingGraph (Fin n) (ZMod k)` induced on `dongVertexSet F i₁ i₂` has maximum degree at most
`max (Finset.univ.sup fun j ↦ #(F j)) q`. -/
theorem maxDegree_induce_dongVertexSet_le_max {n q k : ℕ} [NeZero k]
    (F : Fin q → Finset (Fin n)) (i₁ i₂ : ZMod k) :
    ((hammingGraph (Fin n) (ZMod k)).induce
      (dongVertexSet F i₁ i₂ : Set (Fin n → ZMod k))).maxDegree ≤
      max (Finset.univ.sup fun j ↦ #(F j)) q := by
  refine maxDegree_le_of_forall_degree_le _ _ fun u ↦ ?_
  have hdeg_le :=
    degree_induce_le_card_neighborFinset_inter (hammingGraph (Fin n) (ZMod k))
      (dongVertexSet F i₁ i₂) u
  rcases mem_dongVertexSet.mp u.2 with hu₁ | hu₂
  · have hsub :
        (hammingGraph (Fin n) (ZMod k)).neighborFinset u.1 ∩ dongVertexSet F i₁ i₂ ⊆
          (hammingGraph (Fin n) (ZMod k)).neighborFinset u.1 ∩ hammingNonzeroBlockSlice F i₂ := by
      intro w hw
      obtain ⟨hadj, hw_dong⟩ := Finset.mem_inter.mp hw
      have hadj' := (mem_neighborFinset _ _ _).mp hadj
      rcases mem_dongVertexSet.mp hw_dong with hw₁ | hw₂
      · exact (isIndepSet_hammingZeroBlockSlice F i₁ hu₁ hw₁ hadj'.ne hadj').elim
      · exact Finset.mem_inter.mpr ⟨hadj, hw₂⟩
    exact hdeg_le.trans
      ((Finset.card_le_card hsub).trans
        ((card_neighborFinset_inter_hammingNonzeroBlockSlice_le F hu₁ i₂).trans (le_max_left _ _)))
  · have hsub :
        (hammingGraph (Fin n) (ZMod k)).neighborFinset u.1 ∩ dongVertexSet F i₁ i₂ ⊆
          (hammingGraph (Fin n) (ZMod k)).neighborFinset u.1 ∩ hammingZeroBlockSet k F := by
      intro w hw
      obtain ⟨hadj, hw_dong⟩ := Finset.mem_inter.mp hw
      have hadj' := (mem_neighborFinset _ _ _).mp hadj
      rcases mem_dongVertexSet.mp hw_dong with hw₁ | hw₂
      · exact Finset.mem_inter.mpr ⟨hadj, hammingZeroBlockSlice_subset F i₁ hw₁⟩
      · exact (isIndepSet_hammingNonzeroBlockSlice F i₂ hu₂ hw₂ hadj'.ne hadj').elim
    exact hdeg_le.trans
      ((Finset.card_le_card hsub).trans
        ((card_neighborFinset_inter_hammingZeroBlockSet_le F
          (hammingNonzeroBlockSlice_subset F i₂ hu₂)).trans (le_max_right _ _)))

/-- Whenever `|q - √n| < 1` and `||F j| - √n| < 1` for every `j : Fin q`, the subgraph of
`hammingGraph (Fin n) (ZMod k)` induced on `dongVertexSet F i₁ i₂` has maximum degree at most
`⌈Real.sqrt n⌉₊`. -/
theorem maxDegree_induce_dongVertexSet_le_ceil_sqrt {n q k : ℕ} [NeZero k]
    (F : Fin q → Finset (Fin n)) (i₁ i₂ : ZMod k)
    (hq : |((q : ℝ) - Real.sqrt n)| < 1)
    (hF : ∀ j : Fin q, |((#(F j) : ℝ) - Real.sqrt n)| < 1) :
    ((hammingGraph (Fin n) (ZMod k)).induce
      (dongVertexSet F i₁ i₂ : Set (Fin n → ZMod k))).maxDegree ≤ ⌈Real.sqrt n⌉₊ := by
  refine (maxDegree_induce_dongVertexSet_le_max F i₁ i₂).trans (max_le ?_ ?_)
  · exact Finset.sup_le fun j _ ↦
      nat_le_ceil_of_sub_lt_one (Real.sqrt_nonneg n) (abs_lt.mp (hF j)).2
  · exact nat_le_ceil_of_sub_lt_one (Real.sqrt_nonneg n) (abs_lt.mp hq).2

/-- For the explicit near-`√n` block partition `Papers.arxiv_1912_01780.sqrtBlock n`, every induced
subgraph on `dongVertexSet (sqrtBlock n) i₁ i₂` has maximum degree at most `⌈Real.sqrt n⌉₊`. -/
theorem maxDegree_induce_dongVertexSet_sqrtBlock_le_ceil_sqrt {n k : ℕ} [NeZero k]
    (i₁ i₂ : ZMod k) :
    ((hammingGraph (Fin n) (ZMod k)).induce
      (dongVertexSet (sqrtBlock n) i₁ i₂ : Set (Fin n → ZMod k))).maxDegree ≤ ⌈Real.sqrt n⌉₊ :=
  maxDegree_induce_dongVertexSet_le_ceil_sqrt (sqrtBlock n) i₁ i₂
    (abs_sqrtBlockCount_sub_sqrt_lt_one n) (abs_card_sqrtBlock_sub_sqrt_lt_one n)

end DegreeBound

/-! ### 4. Cardinalities, Congruence Modulo `k`, and Main Upper Bound on `f(H(n, k))` -/

section MainTheorem

/-- For any pairwise-disjoint covering `F : Fin q → Finset (Fin n)` of `Fin n`, the number of
words not vanishing identically on any block `F j` equals `∏ j : Fin q, (k ^ #(F j) - 1)`. -/
theorem card_hammingNonzeroBlockSet (k : ℕ) [NeZero k] {n q : ℕ}
    {F : Fin q → Finset (Fin n)} (hdisj : Pairwise (Disjoint on F))
    (hcov : Finset.univ.biUnion F = Finset.univ) :
    #(hammingNonzeroBlockSet k F) = ∏ j : Fin q, (k ^ #(F j) - 1) := by
  have hexists : ∀ ℓ : Fin n, ∃ j : Fin q, ℓ ∈ F j := fun ℓ ↦ by
    have hmem : ℓ ∈ Finset.univ.biUnion F := hcov ▸ Finset.mem_univ ℓ
    simpa using hmem
  let res : (Fin n → ZMod k) → ∀ j : Fin q, F j → ZMod k := fun v j x ↦ v x.1
  have hbij : Function.Bijective res := by
    refine ⟨fun v₁ v₂ h ↦ funext fun ℓ ↦ ?_, fun g ↦ ?_⟩
    · obtain ⟨j, hℓ⟩ := hexists ℓ
      exact congrFun (congrFun h j) ⟨ℓ, hℓ⟩
    · refine ⟨fun ℓ ↦ g (hexists ℓ).choose ⟨ℓ, (hexists ℓ).choose_spec⟩, ?_⟩
      ext j ⟨ℓ, hℓ⟩
      have hj_eq : (hexists ℓ).choose = j := by
        by_contra hne
        exact Finset.disjoint_left.mp (hdisj hne) (hexists ℓ).choose_spec hℓ
      cases hj_eq
      rfl
  let e : (Fin n → ZMod k) ≃ ∀ j : Fin q, F j → ZMod k := Equiv.ofBijective res hbij
  let P : Finset (∀ j : Fin q, F j → ZMod k) :=
    Fintype.piFinset fun j : Fin q ↦ (Finset.univ : Finset (F j → ZMod k)).erase 0
  have hmap : (hammingNonzeroBlockSet k F).map e.toEmbedding = P := by
    ext g
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, P, Fintype.mem_piFinset,
      Finset.mem_erase, Finset.mem_univ, and_true]
    refine ⟨fun ⟨v, hv, hve⟩ j hzero ↦ ?_, fun hg ↦ ⟨e.symm g, ?_, e.apply_symm_apply g⟩⟩
    · subst hve
      refine mem_hammingNonzeroBlockSet.mp hv j fun ℓ hℓ ↦ ?_
      exact congrFun hzero ⟨ℓ, hℓ⟩
    · rw [mem_hammingNonzeroBlockSet]
      intro j hj
      apply hg j
      ext ⟨ℓ, hℓ⟩
      have hev : e (e.symm g) j ⟨ℓ, hℓ⟩ = g j ⟨ℓ, hℓ⟩ := by
        rw [e.apply_symm_apply]
      exact hev.symm.trans (hj ℓ hℓ)
  calc
    #(hammingNonzeroBlockSet k F) = #((hammingNonzeroBlockSet k F).map e.toEmbedding) :=
      (Finset.card_map _).symm
    _ = #P := congrArg Finset.card hmap
    _ = ∏ j : Fin q, #((Finset.univ : Finset (F j → ZMod k)).erase 0) :=
      Fintype.card_piFinset _
    _ = ∏ j : Fin q, (k ^ #(F j) - 1) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fun,
        Fintype.card_coe, ZMod.card]

/-- For any pairwise-disjoint covering `F : Fin q → Finset (Fin n)` of `Fin n`, the number of
words vanishing identically on at least one block `F j` equals
`k ^ n - ∏ j : Fin q, (k ^ #(F j) - 1)`. -/
theorem card_hammingZeroBlockSet (k : ℕ) [NeZero k] {n q : ℕ}
    {F : Fin q → Finset (Fin n)} (hdisj : Pairwise (Disjoint on F))
    (hcov : Finset.univ.biUnion F = Finset.univ) :
    #(hammingZeroBlockSet k F) = k ^ n - ∏ j : Fin q, (k ^ #(F j) - 1) := by
  have hsum := card_hammingZeroBlockSet_add_card_hammingNonzeroBlockSet k F
  rw [card_hammingNonzeroBlockSet k hdisj hcov] at hsum
  omega

private lemma int_modEq_finset_prod {ι : Type*} (s : Finset ι) (f g : ι → ℤ) (m : ℤ)
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD m]) :
    (∏ i ∈ s, f i) ≡ (∏ i ∈ s, g i) [ZMOD m] := by
  classical
  induction s using Finset.induction with
  | empty => simp [Int.ModEq.refl]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- For `n ≥ 1` and any pairwise-disjoint covering `F : Fin q → Finset (Fin n)` by nonempty blocks,
`(#(hammingZeroBlockSet k F) : ℤ) ≡ (-1) ^ (q + 1) [ZMOD k]` for every nonzero `k` (including
`k = 1`). -/
theorem card_hammingZeroBlockSet_modEq {n q k : ℕ} [NeZero k]
    {F : Fin q → Finset (Fin n)} (hn : 1 ≤ n)
    (hdisj : Pairwise (Disjoint on F)) (hcov : Finset.univ.biUnion F = Finset.univ)
    (hne : ∀ j : Fin q, (F j).Nonempty) :
    (#(hammingZeroBlockSet k F) : ℤ) ≡ (-1 : ℤ) ^ (q + 1) [ZMOD (k : ℤ)] := by
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hsum := card_hammingZeroBlockSet_add_card_hammingNonzeroBlockSet k F
  rw [card_hammingNonzeroBlockSet k hdisj hcov] at hsum
  have hprod_le : (∏ j : Fin q, (k ^ #(F j) - 1)) ≤ k ^ n := by omega
  have hcast :
      (#(hammingZeroBlockSet k F) : ℤ) =
        (k : ℤ) ^ n - ∏ j : Fin q, ((k : ℤ) ^ #(F j) - 1) := by
    rw [card_hammingZeroBlockSet k hdisj hcov, Nat.cast_sub hprod_le, Nat.cast_pow, Nat.cast_prod]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Nat.cast_sub (Nat.one_le_pow _ _ hk1), Nat.cast_pow, Nat.cast_one]
  rw [hcast]
  have hkn : (k : ℤ) ^ n ≡ 0 [ZMOD (k : ℤ)] :=
    Int.modEq_zero_iff_dvd.mpr (dvd_pow_self (k : ℤ) (by omega))
  have hprod :
      (∏ j : Fin q, ((k : ℤ) ^ #(F j) - 1)) ≡ (-1 : ℤ) ^ q [ZMOD (k : ℤ)] := by
    have hcongr := int_modEq_finset_prod Finset.univ (fun j : Fin q ↦ (k : ℤ) ^ #(F j) - 1)
      (fun _ ↦ (-1 : ℤ)) (k : ℤ) fun j _ ↦ by
        have hpos : #(F j) ≠ 0 := (Finset.card_pos.mpr (hne j)).ne'
        have hdvd : (k : ℤ) ^ #(F j) ≡ 0 [ZMOD (k : ℤ)] :=
          Int.modEq_zero_iff_dvd.mpr (dvd_pow_self (k : ℤ) hpos)
        simpa using hdvd.sub_right 1
    simpa using hcongr
  have hsub := hkn.sub hprod
  have hpow : (0 : ℤ) - (-1 : ℤ) ^ q = (-1 : ℤ) ^ (q + 1) := by
    rw [pow_succ]
    ring
  rwa [hpow] at hsub

/-- Modulo-`k` cardinality congruence for `hammingZeroBlockSet k (sqrtBlock n)` when `n ≥ 1` and
`k ≠ 0`. -/
theorem card_hammingZeroBlockSet_sqrtBlock_modEq {n k : ℕ} [NeZero k] (hn : 1 ≤ n) :
    (#(hammingZeroBlockSet k (sqrtBlock n)) : ℤ) ≡
      (-1 : ℤ) ^ (sqrtBlockCount n + 1) [ZMOD (k : ℤ)] :=
  card_hammingZeroBlockSet_modEq hn (pairwise_disjoint_sqrtBlock n) (biUnion_sqrtBlock n)
    fun j ↦ Finset.card_pos.mp (card_sqrtBlock_pos hn j)

/-- For `n ≥ 1`, `k ≥ 2`, and any pairwise-disjoint covering `F : Fin q → Finset (Fin n)` by
nonempty blocks, `k` does not divide `#(hammingZeroBlockSet k F)`. -/
theorem not_dvd_card_hammingZeroBlockSet {n q k : ℕ} [NeZero k]
    {F : Fin q → Finset (Fin n)} (hn : 1 ≤ n) (hk : 2 ≤ k)
    (hdisj : Pairwise (Disjoint on F)) (hcov : Finset.univ.biUnion F = Finset.univ)
    (hne : ∀ j : Fin q, (F j).Nonempty) :
    ¬ k ∣ #(hammingZeroBlockSet k F) := by
  intro hdvd
  have hmod0 : (#(hammingZeroBlockSet k F) : ℤ) ≡ 0 [ZMOD (k : ℤ)] :=
    Int.modEq_zero_iff_dvd.mpr (Int.ofNat_dvd.mpr hdvd)
  have hmod1 := (card_hammingZeroBlockSet_modEq hn hdisj hcov hne).symm.trans hmod0
  have hdvd_unit : (k : ℤ) ∣ (-1 : ℤ) ^ (q + 1) := Int.modEq_zero_iff_dvd.mp hmod1
  have habs : k ∣ 1 := by
    simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hdvd_unit
  have hk_le : k ≤ 1 := Nat.le_of_dvd zero_lt_one habs
  omega

/-- For `n ≥ 1` and `k ≥ 2`, `k` does not divide `#(hammingZeroBlockSet k (sqrtBlock n))`. -/
theorem not_dvd_card_hammingZeroBlockSet_sqrtBlock {n k : ℕ} [NeZero k]
    (hn : 1 ≤ n) (hk : 2 ≤ k) :
    ¬ k ∣ #(hammingZeroBlockSet k (sqrtBlock n)) :=
  not_dvd_card_hammingZeroBlockSet hn hk (pairwise_disjoint_sqrtBlock n) (biUnion_sqrtBlock n)
    fun j ↦ Finset.card_pos.mp (card_sqrtBlock_pos hn j)

/-- Boundary witness at `k = 1`: `1` always divides `#(hammingZeroBlockSet 1 F)`, showing that
the non-divisibility deduction in Lemma 4.6 requires `k ≥ 2`. -/
theorem dvd_card_hammingZeroBlockSet_one {n q : ℕ} (F : Fin q → Finset (Fin n)) :
    1 ∣ #(hammingZeroBlockSet 1 F) :=
  one_dvd _

/-- For `n ≥ 1`, `k ≥ 2`, and any pairwise-disjoint covering `F : Fin q → Finset (Fin n)` by
nonempty blocks, there exist `i₁, i₂ : ZMod k` such that `#(dongVertexSet F i₁ i₂)` strictly
exceeds the independence number `(hammingGraph (Fin n) (ZMod k)).indepNum`. -/
theorem exists_indepNum_lt_card_dongVertexSet {n q k : ℕ} [NeZero k]
    {F : Fin q → Finset (Fin n)} (hn : 1 ≤ n) (hk : 2 ≤ k)
    (hdisj : Pairwise (Disjoint on F)) (hcov : Finset.univ.biUnion F = Finset.univ)
    (hne : ∀ j : Fin q, (F j).Nonempty) :
    ∃ i₁ i₂ : ZMod k, (hammingGraph (Fin n) (ZMod k)).indepNum < #(dongVertexSet F i₁ i₂) := by
  obtain ⟨i₁, -, hi₁⟩ :=
    Finset.exists_max_image Finset.univ (fun i : ZMod k ↦ #(hammingZeroBlockSlice F i))
      Finset.univ_nonempty
  obtain ⟨i₂, -, hi₂⟩ :=
    Finset.exists_max_image Finset.univ (fun i : ZMod k ↦ #(hammingNonzeroBlockSlice F i))
      Finset.univ_nonempty
  refine ⟨i₁, i₂, ?_⟩
  have hX_le : #(hammingZeroBlockSet k F) ≤ k * #(hammingZeroBlockSlice F i₁) := by
    calc
      #(hammingZeroBlockSet k F) = ∑ i : ZMod k, #(hammingZeroBlockSlice F i) :=
        (sum_card_hammingZeroBlockSlice k F).symm
      _ ≤ ∑ _i : ZMod k, #(hammingZeroBlockSlice F i₁) :=
        Finset.sum_le_sum fun i _ ↦ hi₁ i (Finset.mem_univ i)
      _ = k * #(hammingZeroBlockSlice F i₁) := by simp [ZMod.card]
  have hX_ne : #(hammingZeroBlockSet k F) ≠ k * #(hammingZeroBlockSlice F i₁) := fun heq ↦
    not_dvd_card_hammingZeroBlockSet hn hk hdisj hcov hne ⟨#(hammingZeroBlockSlice F i₁), heq⟩
  have hX_lt : #(hammingZeroBlockSet k F) < k * #(hammingZeroBlockSlice F i₁) :=
    lt_of_le_of_ne hX_le hX_ne
  have hY_le : #(hammingNonzeroBlockSet k F) ≤ k * #(hammingNonzeroBlockSlice F i₂) := by
    calc
      #(hammingNonzeroBlockSet k F) = ∑ i : ZMod k, #(hammingNonzeroBlockSlice F i) :=
        (sum_card_hammingNonzeroBlockSlice k F).symm
      _ ≤ ∑ _i : ZMod k, #(hammingNonzeroBlockSlice F i₂) :=
        Finset.sum_le_sum fun i _ ↦ hi₂ i (Finset.mem_univ i)
      _ = k * #(hammingNonzeroBlockSlice F i₂) := by simp [ZMod.card]
  have htot : k * k ^ (n - 1) < k * #(dongVertexSet F i₁ i₂) := by
    have hkn : k * k ^ (n - 1) = k ^ n := by
      conv_rhs => rw [← Nat.sub_add_cancel hn, pow_succ']
    rw [hkn, ← card_hammingZeroBlockSet_add_card_hammingNonzeroBlockSet k F, card_dongVertexSet,
      Nat.mul_add]
    omega
  rw [indepNum_hammingGraph_zmod hn]
  exact (Nat.mul_lt_mul_left (by omega : 0 < k)).mp htot

/-- For `n ≥ 1` and `k ≥ 2`, there exist `i₁, i₂ : ZMod k` such that
`#(dongVertexSet (sqrtBlock n) i₁ i₂)` strictly exceeds
`(hammingGraph (Fin n) (ZMod k)).indepNum`. -/
theorem exists_indepNum_lt_card_dongVertexSet_sqrtBlock {n k : ℕ} [NeZero k]
    (hn : 1 ≤ n) (hk : 2 ≤ k) :
    ∃ i₁ i₂ : ZMod k,
      (hammingGraph (Fin n) (ZMod k)).indepNum < #(dongVertexSet (sqrtBlock n) i₁ i₂) :=
  exists_indepNum_lt_card_dongVertexSet hn hk (pairwise_disjoint_sqrtBlock n)
    (biUnion_sqrtBlock n) fun j ↦ Finset.card_pos.mp (card_sqrtBlock_pos hn j)

/-- Boundary witness at `k = 1`: for `n ≥ 1`, no vertex subset of
`hammingGraph (Fin n) (ZMod 1)` has cardinality strictly greater than
`(hammingGraph (Fin n) (ZMod 1)).indepNum`. -/
theorem not_exists_induce_hammingGraph_zmod_one_indepNum_lt_card {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∃ W : Finset (Fin n → ZMod 1), (hammingGraph (Fin n) (ZMod 1)).indepNum < #W := by
  rintro ⟨W, hW⟩
  rw [indepNum_hammingGraph_zmod hn, one_pow] at hW
  have hle : #W ≤ Fintype.card (Fin n → ZMod 1) := W.card_le_univ
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, one_pow] at hle
  omega

/-- Boundary witness at `k = 1`: for `n ≥ 1` and any block family `F`, no residue pair
`(i₁, i₂) : ZMod 1 × ZMod 1` satisfies
`(hammingGraph (Fin n) (ZMod 1)).indepNum < #(dongVertexSet F i₁ i₂)`. -/
theorem not_exists_indepNum_lt_card_dongVertexSet_one {n q : ℕ} (hn : 1 ≤ n)
    (F : Fin q → Finset (Fin n)) :
    ¬ ∃ i₁ i₂ : ZMod 1,
      (hammingGraph (Fin n) (ZMod 1)).indepNum < #(dongVertexSet F i₁ i₂) := by
  rintro ⟨i₁, i₂, hlt⟩
  exact not_exists_induce_hammingGraph_zmod_one_indepNum_lt_card hn
    ⟨dongVertexSet F i₁ i₂, hlt⟩

/-- Boundary witness at `k = 1`: for `n ≥ 1`, no vertex subset of
`uniformHammingGraph n 1` has cardinality strictly greater than
`(uniformHammingGraph n 1).indepNum`. -/
theorem not_exists_induce_uniformHammingGraph_one_indepNum_lt_card {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∃ W : Finset (Fin n → Fin 1), (uniformHammingGraph n 1).indepNum < #W := by
  rintro ⟨W, hW⟩
  rw [indepNum_uniformHammingGraph hn le_rfl, one_pow] at hW
  have hle : #W ≤ Fintype.card (Fin n → Fin 1) := W.card_le_univ
  simp only [Fintype.card_fun, Fintype.card_fin, one_pow] at hle
  omega

/-- For all `n ≥ 1` and `k ≥ 2`, `hammingGraph (Fin n) (ZMod k)` has a bipartite induced subgraph
with strictly more than `(hammingGraph (Fin n) (ZMod k)).indepNum` vertices and maximum degree at
most `⌈Real.sqrt n⌉₊`. -/
theorem exists_bipartite_induce_hammingGraph_zmod_le_ceil_sqrt {n k : ℕ} [NeZero k]
    (hn : 1 ≤ n) (hk : 2 ≤ k) :
    ∃ W : Finset (Fin n → ZMod k),
      (hammingGraph (Fin n) (ZMod k)).indepNum < #W ∧
      ((hammingGraph (Fin n) (ZMod k)).induce (W : Set (Fin n → ZMod k))).IsBipartite ∧
      ((hammingGraph (Fin n) (ZMod k)).induce (W : Set (Fin n → ZMod k))).maxDegree ≤
        ⌈Real.sqrt n⌉₊ := by
  obtain ⟨i₁, i₂, hcard⟩ := exists_indepNum_lt_card_dongVertexSet_sqrtBlock hn hk
  exact ⟨dongVertexSet (sqrtBlock n) i₁ i₂, hcard,
    isBipartite_induce_dongVertexSet (sqrtBlock n) i₁ i₂,
    maxDegree_induce_dongVertexSet_sqrtBlock_le_ceil_sqrt i₁ i₂⟩

/-- For all `n ≥ 1` and `k ≥ 2`, `hammingGraph (Fin n) (ZMod k)` has a bipartite induced subgraph
on `(hammingGraph (Fin n) (ZMod k)).indepNum + 1` vertices with maximum degree at most
`⌈Real.sqrt n⌉₊`. -/
theorem exists_succ_indepNum_bipartite_induce_hammingGraph_zmod {n k : ℕ} [NeZero k]
    (hn : 1 ≤ n) (hk : 2 ≤ k) :
    ∃ W : Finset (Fin n → ZMod k),
      #W = (hammingGraph (Fin n) (ZMod k)).indepNum + 1 ∧
      ((hammingGraph (Fin n) (ZMod k)).induce (W : Set (Fin n → ZMod k))).IsBipartite ∧
      ((hammingGraph (Fin n) (ZMod k)).induce (W : Set (Fin n → ZMod k))).maxDegree ≤
        ⌈Real.sqrt n⌉₊ := by
  obtain ⟨W₀, hlt, hbip, hdeg⟩ := exists_bipartite_induce_hammingGraph_zmod_le_ceil_sqrt hn hk
  obtain ⟨W, hsub, hcard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hlt)
  exact ⟨W, hcard, isBipartite_induce_mono (Finset.coe_subset.mpr hsub) hbip,
    (maxDegree_induce_mono (hammingGraph (Fin n) (ZMod k)) hsub).trans hdeg⟩

/-- For all `n ≥ 1` and `k ≥ 2`, `minInducedMaxDegree (hammingGraph (Fin n) (ZMod k)) ≤
⌈Real.sqrt n⌉₊`. -/
theorem minInducedMaxDegree_hammingGraph_zmod_le_ceil_sqrt {n k : ℕ} [NeZero k]
    (hn : 1 ≤ n) (hk : 2 ≤ k) :
    minInducedMaxDegree (hammingGraph (Fin n) (ZMod k)) ≤ ⌈Real.sqrt n⌉₊ := by
  obtain ⟨W, hlt, -, hdeg⟩ := exists_bipartite_induce_hammingGraph_zmod_le_ceil_sqrt hn hk
  exact (minInducedMaxDegree_le_of_lt_card (hammingGraph (Fin n) (ZMod k)) hlt).trans hdeg

private lemma iso_map_induce_bipartite_maxDegree {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (U : Finset V) (hbip : (G.induce (U : Set V)).IsBipartite) :
    let U' : Finset W := U.map e.toEquiv.toEmbedding
    #U' = #U ∧
      (H.induce (U' : Set W)).IsBipartite ∧
      (H.induce (U' : Set W)).maxDegree = (G.induce (U : Set V)).maxDegree := by
  intro U'
  have hbij : Set.BijOn e (U : Set V) (U' : Set W) := by
    refine ⟨fun a ha ↦ ?_, e.injective.injOn, fun b hb ↦ ?_⟩
    · simp only [U', Finset.coe_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv,
        Set.mem_image, Finset.mem_coe]
      exact ⟨a, ha, rfl⟩
    · simp only [U', Finset.coe_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv,
        Set.mem_image, Finset.mem_coe] at hb
      exact hb
  have hiso : G.induce (U : Set V) ≃g H.induce (U' : Set W) := e.induce hbij
  obtain ⟨c⟩ := hbip
  refine ⟨Finset.card_map _,
    ⟨Coloring.mk (fun x ↦ c (hiso.symm x)) fun hadj ↦ c.valid (hiso.symm.map_adj_iff.mpr hadj)⟩,
    hiso.maxDegree_eq.symm⟩

/-- For all `n ≥ 1` and `k ≥ 2`, the uniform Hamming graph `uniformHammingGraph n k` has a
bipartite induced subgraph with strictly more than `(uniformHammingGraph n k).indepNum` vertices
and maximum degree at most `⌈Real.sqrt n⌉₊`. -/
theorem exists_bipartite_induce_uniformHammingGraph_le_ceil_sqrt {n k : ℕ}
    (hn : 1 ≤ n) (hk : 2 ≤ k) :
    ∃ W : Finset (Fin n → Fin k),
      (uniformHammingGraph n k).indepNum < #W ∧
      ((uniformHammingGraph n k).induce (W : Set (Fin n → Fin k))).IsBipartite ∧
      ((uniformHammingGraph n k).induce (W : Set (Fin n → Fin k))).maxDegree ≤
        ⌈Real.sqrt n⌉₊ := by
  have : NeZero k := ⟨by omega⟩
  obtain ⟨U, hlt, hbip, hdeg⟩ := exists_bipartite_induce_hammingGraph_zmod_le_ceil_sqrt hn hk
  obtain ⟨hcard, hbip', hdeg_eq⟩ :=
    iso_map_induce_bipartite_maxDegree (hammingGraphZModIsoUniform n k) U hbip
  refine ⟨U.map (hammingGraphZModIsoUniform n k).toEquiv.toEmbedding, ?_, hbip',
    hdeg_eq.trans_le hdeg⟩
  rw [hcard, indepNum_uniformHammingGraph hn (by omega), ← indepNum_hammingGraph_zmod hn]
  exact hlt

/-- For all `n ≥ 1` and `k ≥ 2`, `uniformHammingGraph n k` has a bipartite induced subgraph on
`(uniformHammingGraph n k).indepNum + 1` vertices with maximum degree at most `⌈Real.sqrt n⌉₊`. -/
theorem exists_succ_indepNum_bipartite_induce_uniformHammingGraph {n k : ℕ}
    (hn : 1 ≤ n) (hk : 2 ≤ k) :
    ∃ W : Finset (Fin n → Fin k),
      #W = (uniformHammingGraph n k).indepNum + 1 ∧
      ((uniformHammingGraph n k).induce (W : Set (Fin n → Fin k))).IsBipartite ∧
      ((uniformHammingGraph n k).induce (W : Set (Fin n → Fin k))).maxDegree ≤
        ⌈Real.sqrt n⌉₊ := by
  obtain ⟨W₀, hlt, hbip, hdeg⟩ := exists_bipartite_induce_uniformHammingGraph_le_ceil_sqrt hn hk
  obtain ⟨W, hsub, hcard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hlt)
  exact ⟨W, hcard, isBipartite_induce_mono (Finset.coe_subset.mpr hsub) hbip,
    (maxDegree_induce_mono (uniformHammingGraph n k) hsub).trans hdeg⟩

/-- For all `n ≥ 1` and `k ≥ 2`, `minInducedMaxDegree (uniformHammingGraph n k) ≤
⌈Real.sqrt n⌉₊`. -/
theorem minInducedMaxDegree_uniformHammingGraph_le_ceil_sqrt {n k : ℕ}
    (hn : 1 ≤ n) (hk : 2 ≤ k) :
    minInducedMaxDegree (uniformHammingGraph n k) ≤ ⌈Real.sqrt n⌉₊ := by
  have : NeZero k := ⟨by omega⟩
  rw [← Iso.minInducedMaxDegree_eq (hammingGraphZModIsoUniform n k)]
  exact minInducedMaxDegree_hammingGraph_zmod_le_ceil_sqrt hn hk

/-- Over any nonempty finite coordinate type `ι` and nontrivial finite alphabet `α`,
`hammingGraph ι α` has a bipartite induced subgraph with strictly more than
`(hammingGraph ι α).indepNum` vertices and maximum degree at most
`⌈Real.sqrt (Fintype.card ι)⌉₊`. -/
theorem exists_bipartite_induce_hammingGraph_le_ceil_sqrt {ι α : Type*}
    [Fintype ι] [Nonempty ι] [Finite α] [DecidableEq α] [Nontrivial α] :
    ∃ W : Finset (ι → α),
      (hammingGraph ι α).indepNum < #W ∧
      ((hammingGraph ι α).induce (W : Set (ι → α))).IsBipartite ∧
      ((hammingGraph ι α).induce (W : Set (ι → α))).maxDegree ≤
        ⌈Real.sqrt (Fintype.card ι)⌉₊ := by
  cases nonempty_fintype α
  have hn : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hk : 2 ≤ Fintype.card α := Fintype.one_lt_card
  obtain ⟨U, hlt, hbip, hdeg⟩ := exists_bipartite_induce_uniformHammingGraph_le_ceil_sqrt hn hk
  let e : uniformHammingGraph (Fintype.card ι) (Fintype.card α) ≃g hammingGraph ι α :=
    hammingGraphCongr (Fintype.equivFin ι).symm (Fintype.equivFin α).symm
  obtain ⟨hcard, hbip', hdeg_eq⟩ := iso_map_induce_bipartite_maxDegree e U hbip
  refine ⟨U.map e.toEquiv.toEmbedding, ?_, hbip', hdeg_eq.trans_le hdeg⟩
  rw [hcard, indepNum_hammingGraph, ← indepNum_uniformHammingGraph hn (by omega)]
  exact hlt

/-- Over any nonempty finite coordinate type `ι` and nontrivial finite alphabet `α`,
`hammingGraph ι α` has a bipartite induced subgraph on `(hammingGraph ι α).indepNum + 1` vertices
with maximum degree at most `⌈Real.sqrt (Fintype.card ι)⌉₊`. -/
theorem exists_succ_indepNum_bipartite_induce_hammingGraph {ι α : Type*}
    [Fintype ι] [Nonempty ι] [Finite α] [DecidableEq α] [Nontrivial α] :
    ∃ W : Finset (ι → α),
      #W = (hammingGraph ι α).indepNum + 1 ∧
      ((hammingGraph ι α).induce (W : Set (ι → α))).IsBipartite ∧
      ((hammingGraph ι α).induce (W : Set (ι → α))).maxDegree ≤
        ⌈Real.sqrt (Fintype.card ι)⌉₊ := by
  obtain ⟨W₀, hlt, hbip, hdeg⟩ :=
    exists_bipartite_induce_hammingGraph_le_ceil_sqrt (ι := ι) (α := α)
  obtain ⟨W, hsub, hcard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hlt)
  exact ⟨W, hcard, isBipartite_induce_mono (Finset.coe_subset.mpr hsub) hbip,
    (maxDegree_induce_mono (hammingGraph ι α) hsub).trans hdeg⟩

/-- Over any nonempty finite coordinate type `ι` and nontrivial finite alphabet `α`,
`minInducedMaxDegree (hammingGraph ι α) ≤ ⌈Real.sqrt (Fintype.card ι)⌉₊`. -/
theorem minInducedMaxDegree_hammingGraph_le_ceil_sqrt {ι α : Type*}
    [Fintype ι] [Nonempty ι] [Finite α] [Nontrivial α] :
    minInducedMaxDegree (hammingGraph ι α) ≤ ⌈Real.sqrt (Fintype.card ι)⌉₊ := by
  cases nonempty_fintype α
  let e : hammingGraph ι α ≃g uniformHammingGraph (Fintype.card ι) (Fintype.card α) :=
    hammingGraphCongr (Fintype.equivFin ι) (Fintype.equivFin α)
  rw [Iso.minInducedMaxDegree_eq e]
  exact minInducedMaxDegree_uniformHammingGraph_le_ceil_sqrt Fintype.card_pos Fintype.one_lt_card

/-- **Intended-domain witness on the ternary 4-cube $H(4, 3)$**: `uniformHammingGraph 4 3`
(an $8$-regular graph on $3^4 = 81$ vertices with independence number $27$) admits a bipartite
induced subgraph on strictly more than `27` vertices with maximum degree at most `2`. -/
theorem exists_bipartite_induce_uniformHammingGraph_four_three :
    ∃ W : Finset (Fin 4 → Fin 3),
      27 < #W ∧
      ((uniformHammingGraph 4 3).induce (W : Set (Fin 4 → Fin 3))).IsBipartite ∧
      ((uniformHammingGraph 4 3).induce (W : Set (Fin 4 → Fin 3))).maxDegree ≤ 2 := by
  obtain ⟨W, hlt, hbip, hdeg⟩ :=
    exists_bipartite_induce_uniformHammingGraph_le_ceil_sqrt (n := 4) (k := 3)
      (by decide) (by decide)
  rw [indepNum_uniformHammingGraph (by decide) (by decide)] at hlt
  have hceil : ⌈Real.sqrt (4 : ℕ)⌉₊ = 2 := by
    have h4 : ((4 : ℕ) : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [h4, Real.sqrt_sq (by positivity)]
    exact_mod_cast Nat.ceil_natCast 2
  exact ⟨W, by simpa using hlt, hbip, hceil ▸ hdeg⟩

end MainTheorem

end Papers.arxiv_1912_01780

end

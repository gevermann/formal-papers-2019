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

public import Mathlib.Data.Finset.Basic
public import Mathlib.Order.WithBot
public import Papers.arxiv_1901_11453.DogKeeper
public import Papers.arxiv_1901_11453.MetricSubsetSpace
public import Papers.arxiv_1901_11453.SubsequenceL2
public import Papers.arxiv_1901_11453.SubsetHausdorff
public import Papers.arxiv_1901_11453.SuperMTree
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith

/-!
# Building the SuperM-Tree: Virtual Distance, Promotion, Partition, Split, and Insert (Section 3.3)

This module formalizes Section 3.3 (`sec:buildingmtree`, `main.tex:526-707`) of Jörg P. Bachmann,
*"The SuperM-Tree: Indexing metric spaces with sized objects"* (`arXiv:1901.11453`), together with
multi-level non-vacuity witnesses across all concrete metric subset spaces in the paper.

## Main definitions

* `Papers.arxiv_1901_11453.virtualDist`, `Papers.arxiv_1901_11453.realVirtualDist`, and
  `Papers.arxiv_1901_11453.virtualOverlap`: Virtual distance `v_ℛ(S, T)` (Definition 9,
  `main.tex:651-658`) and virtual overlap `r(S) + r(T) - v_ℛ(S, T)` (`main.tex:661`).
* `Papers.arxiv_1901_11453.partition`: Algorithm 4 (`alg:partition`, `main.tex:602-611`),
  generalized hyperplane partitioning.
* `Papers.arxiv_1901_11453.minElements`, `Papers.arxiv_1901_11453.promotionCandidates`, and
  `Papers.arxiv_1901_11453.promote`: Algorithm 5 (`alg:promote`, `main.tex:663-682`), minimal
  candidate selection and minimum-virtual-overlap promotion with optional large-node filter.
* `Papers.arxiv_1901_11453.SuperMTree.updateParentDist`,
  `Papers.arxiv_1901_11453.SuperMTree.recomputeRadius`,
  `Papers.arxiv_1901_11453.SuperMTree.splitLeafEntries`,
  `Papers.arxiv_1901_11453.SuperMTree.splitInternalEntries`, and
  `Papers.arxiv_1901_11453.SuperMTree.insert`: Algorithms 2 and 3 (`alg:insert`, `alg:split`,
  `main.tex:546-591`).

## Main results

* `Papers.arxiv_1901_11453.virtualDist_comm`, `Papers.arxiv_1901_11453.virtualDist_nonneg`,
  `Papers.arxiv_1901_11453.virtualDist_anti`, and
  `Papers.arxiv_1901_11453.virtualOverlap_prune_disjoint`: Symmetry, nonnegativity,
  antitonicity, and joint subtree-pruning guarantee for virtual distance and virtual overlap.
* `Papers.arxiv_1901_11453.two_le_card_promotionCandidates`,
  `Papers.arxiv_1901_11453.upperBounds_nonempty_of_mem_promotionCandidates`,
  `Papers.arxiv_1901_11453.partition_preserves_order_of_candidates`, and
  `Papers.arxiv_1901_11453.promote_spec`: Correctness of Algorithm 4 and Algorithm 5.
* `Papers.arxiv_1901_11453.SuperMTree.recomputeRadius_covers`,
  `Papers.arxiv_1901_11453.SuperMTree.splitLeafEntries_valid`,
  `Papers.arxiv_1901_11453.SuperMTree.splitInternalEntries_valid`,
  `Papers.arxiv_1901_11453.SuperMTree.insert_isValid`,
  `Papers.arxiv_1901_11453.SuperMTree.insert_isBalanced`,
  `Papers.arxiv_1901_11453.SuperMTree.mem_insert_objects`, and
  `Papers.arxiv_1901_11453.SuperMTree.mem_rangeQuery_insert_iff`: Full invariant preservation
  and query-after-insert exactness for Algorithms 2 and 3.
* `Papers.arxiv_1901_11453.superMTree_l2_witness`,
  `Papers.arxiv_1901_11453.superMTree_sdk_witness`,
  `Papers.arxiv_1901_11453.superMTree_shd_witness`, and
  `Papers.arxiv_1901_11453.superMTree_literal_witness`: Concrete multi-level non-vacuity
  witnesses across all three concrete spaces and a literal asymmetric `MetricSubsetSpace`.
-/

public section

namespace Papers.arxiv_1901_11453

/-! ### Definition 9: Virtual Distance and Virtual Overlap (`main.tex:651-662`) -/

/-- The subset of reference objects `R ∈ ℛ` that dominate both `S` and `T` (`S ⊑ R` and `T ⊑ R`),
forming the index set of Definition 9 (`main.tex:655`). -/
noncomputable def upperBounds {α : Type*} (M : PseudoMetricSubsetSpace α)
    (ℛ : Finset α) (S T : α) : Finset α := by
  classical
  exact ℛ.filter fun R ↦ M.le S R ∧ M.le T R

/-- Membership characterization for `upperBounds`. -/
theorem mem_upperBounds {α : Type*} {M : PseudoMetricSubsetSpace α}
    {ℛ : Finset α} {S T R : α} :
    R ∈ upperBounds M ℛ S T ↔ R ∈ ℛ ∧ M.le S R ∧ M.le T R := by
  classical
  simp [upperBounds]

/-- `upperBounds` is symmetric in `S` and `T`. -/
theorem upperBounds_comm {α : Type*} (M : PseudoMetricSubsetSpace α)
    (ℛ : Finset α) (S T : α) :
    upperBounds M ℛ S T = upperBounds M ℛ T S := by
  ext R
  simp only [mem_upperBounds]
  tauto

/-- Definition 9 (`main.tex:651-658`): Virtual distance of `S` and `T` with respect to a finite
set `ℛ` of metric subset objects, taking values in `WithTop ℝ` (`⊤` when no `R ∈ ℛ` dominates
both `S` and `T`):
`v_ℛ(S, T) := min_{R ∈ ℛ, S, T ⊑ R} { d(T, R) + d(S, R) }`. -/
noncomputable def virtualDist {α : Type*} (M : PseudoMetricSubsetSpace α)
    (ℛ : Finset α) (S T : α) : WithTop ℝ :=
  (upperBounds M ℛ S T).inf fun R ↦ ((M.dist T R + M.dist S R : ℝ) : WithTop ℝ)

/-- Real-valued virtual distance when `upperBounds M ℛ S T` is nonempty. -/
noncomputable def realVirtualDist {α : Type*} (M : PseudoMetricSubsetSpace α)
    (ℛ : Finset α) (S T : α) (hne : (upperBounds M ℛ S T).Nonempty) : ℝ :=
  (upperBounds M ℛ S T).inf' hne fun R ↦ M.dist T R + M.dist S R

/-- Virtual overlap `r(S) + r(T) - v_ℛ(S, T)` (`main.tex:661`). -/
noncomputable def virtualOverlap {α : Type*} (M : PseudoMetricSubsetSpace α)
    (ℛ : Finset α) (S T : α) (rS rT : ℝ) (hne : (upperBounds M ℛ S T).Nonempty) : ℝ :=
  rS + rT - realVirtualDist M ℛ S T hne

/-- Coercion from `realVirtualDist` to `WithTop ℝ` equals `virtualDist`. -/
theorem coe_realVirtualDist {α : Type*} (M : PseudoMetricSubsetSpace α)
    (ℛ : Finset α) (S T : α) (hne : (upperBounds M ℛ S T).Nonempty) :
    (realVirtualDist M ℛ S T hne : WithTop ℝ) = virtualDist M ℛ S T := by
  unfold realVirtualDist virtualDist
  exact Finset.coe_inf' hne (fun R ↦ M.dist T R + M.dist S R)

/-- Symmetry of virtual distance: `v_ℛ(S, T) = v_ℛ(T, S)`. -/
theorem virtualDist_comm {α : Type*} (M : PseudoMetricSubsetSpace α)
    (ℛ : Finset α) (S T : α) :
    virtualDist M ℛ S T = virtualDist M ℛ T S := by
  unfold virtualDist
  rw [upperBounds_comm]
  refine Finset.inf_congr rfl fun R _ ↦ ?_
  rw [add_comm]

/-- Nonnegativity of `virtualDist`. -/
theorem virtualDist_nonneg {α : Type*} (M : PseudoMetricSubsetSpace α)
    (ℛ : Finset α) (S T : α) :
    (0 : WithTop ℝ) ≤ virtualDist M ℛ S T := by
  unfold virtualDist
  rw [Finset.le_inf_iff]
  intro R _
  exact WithTop.coe_le_coe.mpr (add_nonneg (M.dist_nonneg T R) (M.dist_nonneg S R))

/-- Antitonicity of `virtualDist` in the reference set `ℛ`: enlarging `ℛ` can only decrease
`v_ℛ(S, T)`. -/
theorem virtualDist_anti {α : Type*} (M : PseudoMetricSubsetSpace α)
    {ℛ₁ ℛ₂ : Finset α} (hsub : ℛ₁ ⊆ ℛ₂) (S T : α) :
    virtualDist M ℛ₂ S T ≤ virtualDist M ℛ₁ S T := by
  unfold virtualDist
  refine Finset.inf_mono ?_
  intro R hR
  rw [mem_upperBounds] at hR ⊢
  exact ⟨hsub hR.1, hR.2⟩

/-- Upper bound for `virtualDist`: for every `R ∈ ℛ` with `S ⊑ R` and `T ⊑ R`,
`v_ℛ(S, T) ≤ d(T, R) + d(S, R)`. -/
theorem virtualDist_le_add {α : Type*} (M : PseudoMetricSubsetSpace α)
    {ℛ : Finset α} {S T R : α} (hR : R ∈ ℛ) (hSR : M.le S R) (hTR : M.le T R) :
    virtualDist M ℛ S T ≤ ((M.dist T R + M.dist S R : ℝ) : WithTop ℝ) :=
  Finset.inf_le (f := fun r ↦ ((M.dist T r + M.dist S r : ℝ) : WithTop ℝ))
    (mem_upperBounds.mpr ⟨hR, hSR, hTR⟩)

/-- Upper bound for `realVirtualDist`. -/
theorem realVirtualDist_le_add {α : Type*} (M : PseudoMetricSubsetSpace α)
    {ℛ : Finset α} {S T R : α} (hne : (upperBounds M ℛ S T).Nonempty)
    (hR : R ∈ ℛ) (hSR : M.le S R) (hTR : M.le T R) :
    realVirtualDist M ℛ S T hne ≤ M.dist T R + M.dist S R :=
  Finset.inf'_le (fun r ↦ M.dist T r + M.dist S r) (mem_upperBounds.mpr ⟨hR, hSR, hTR⟩)

/-- Joint-pruning guarantee motivating virtual overlap (`main.tex:659-661`): if `Q ∈ ℛ` satisfies
`S ⊑ Q` and `T ⊑ Q`, and `virtualOverlap M ℛ S T rS rT hne < -(2 * rQ)`, then Lemma 7 prunes
at least one of the two routing objects `S` or `T` (`d(S, Q) > rQ + rS` or `d(T, Q) > rQ + rT`). -/
theorem virtualOverlap_prune_disjoint {α : Type*} (M : PseudoMetricSubsetSpace α)
    {ℛ : Finset α} {S T Q : α} {rS rT rQ : ℝ}
    (hne : (upperBounds M ℛ S T).Nonempty)
    (hQ : Q ∈ ℛ) (hSQ : M.le S Q) (hTQ : M.le T Q)
    (hov : virtualOverlap M ℛ S T rS rT hne < -(2 * rQ)) :
    M.dist S Q > rQ + rS ∨ M.dist T Q > rQ + rT := by
  have hle := realVirtualDist_le_add M hne hQ hSQ hTQ
  unfold virtualOverlap at hov
  by_contra hboth
  push Not at hboth
  linarith

/-! ### Algorithm 4: Generalized Hyperplane Partition (`alg:partition`, `main.tex:602-611`) -/

/-- Algorithm 4 (`alg:partition`, `main.tex:602-611`): partitions `N` into
`N₁ := { O_j ∈ N | d(O₁, O_j) < d(O₂, O_j) }` and `N₂ := N \ N₁`. -/
noncomputable def partition {α : Type*} (M : PseudoMetricSubsetSpace α)
    (N : Finset α) (O₁ O₂ : α) : Finset α × Finset α := by
  classical
  exact (N.filter fun x ↦ M.dist O₁ x < M.dist O₂ x,
    N.filter fun x ↦ ¬ M.dist O₁ x < M.dist O₂ x)

/-- Membership in the first block `N₁` of `partition`. -/
theorem mem_partition_fst {α : Type*} {M : PseudoMetricSubsetSpace α}
    {N : Finset α} {O₁ O₂ x : α} :
    x ∈ (partition M N O₁ O₂).1 ↔ x ∈ N ∧ M.dist O₁ x < M.dist O₂ x := by
  classical
  simp [partition]

/-- Membership in the second block `N₂` of `partition`. -/
theorem mem_partition_snd {α : Type*} {M : PseudoMetricSubsetSpace α}
    {N : Finset α} {O₁ O₂ x : α} :
    x ∈ (partition M N O₁ O₂).2 ↔ x ∈ N ∧ ¬ M.dist O₁ x < M.dist O₂ x := by
  classical
  simp [partition]

/-- The second block of `partition` equals `N \ N₁` (`main.tex:607`). -/
theorem partition_snd_eq_sdiff {α : Type*} [DecidableEq α]
    (M : PseudoMetricSubsetSpace α) (N : Finset α) (O₁ O₂ : α) :
    (partition M N O₁ O₂).2 = N \ (partition M N O₁ O₂).1 := by
  ext x
  simp only [mem_partition_snd, Finset.mem_sdiff, mem_partition_fst]
  tauto

/-- The two blocks of `partition` cover `N`: `N₁ ∪ N₂ = N`. -/
theorem partition_union {α : Type*} [DecidableEq α]
    (M : PseudoMetricSubsetSpace α) (N : Finset α) (O₁ O₂ : α) :
    (partition M N O₁ O₂).1 ∪ (partition M N O₁ O₂).2 = N := by
  ext x
  simp only [Finset.mem_union, mem_partition_fst, mem_partition_snd]
  tauto

/-- The two blocks of `partition` are disjoint. -/
theorem partition_disjoint {α : Type*} (M : PseudoMetricSubsetSpace α)
    (N : Finset α) (O₁ O₂ : α) :
    Disjoint (partition M N O₁ O₂).1 (partition M N O₁ O₂).2 := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  exact (mem_partition_snd.mp hx2).2 (mem_partition_fst.mp hx1).2

/-! ### Algorithm 5: Promotion Strategy (`alg:promote`, `main.tex:663-682`) -/

/-- Set of minimal elements of a finite node `N` under the total preorder `⊑` (`main.tex:667`):
`C₀ := { O ∈ N | ∀ O_i ∈ N, O ⊑ O_i }`. -/
noncomputable def minElements {α : Type*} (M : PseudoMetricSubsetSpace α)
    (N : Finset α) : Finset α := by
  classical
  exact N.filter fun O ↦ ∀ O_i ∈ N, M.le O O_i

/-- Membership characterization for `minElements`. -/
theorem mem_minElements {α : Type*} {M : PseudoMetricSubsetSpace α}
    {N : Finset α} {O : α} :
    O ∈ minElements M N ↔ O ∈ N ∧ ∀ O_i ∈ N, M.le O O_i := by
  classical
  simp [minElements]

/-- `minElements M N ⊆ N`. -/
theorem minElements_subset {α : Type*} (M : PseudoMetricSubsetSpace α) (N : Finset α) :
    minElements M N ⊆ N := by
  intro x hx
  exact (mem_minElements.mp hx).1

/-- Every nonempty finite set has at least one minimal element under a total preorder. -/
theorem minElements_nonempty {α : Type*} (M : PseudoMetricSubsetSpace α)
    {N : Finset α} (hN : N.Nonempty) :
    (minElements M N).Nonempty := by
  classical
  induction N using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hN).elim
  | insert a s ha ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨m, hm⟩ := ih hs
      obtain ⟨hms, hm_le⟩ := mem_minElements.mp hm
      rcases M.preorder.le_total a m with ham | hma
      · refine ⟨a, mem_minElements.mpr ⟨Finset.mem_insert_self a s, fun x hx ↦ ?_⟩⟩
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact M.preorder.le_refl _
        · exact M.preorder.le_trans ham (hm_le x hxs)
      · refine ⟨m, mem_minElements.mpr ⟨Finset.mem_insert_of_mem hms, fun x hx ↦ ?_⟩⟩
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact hma
        · exact hm_le x hxs
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      refine ⟨a, mem_minElements.mpr ⟨Finset.mem_singleton_self a, fun x hx ↦ ?_⟩⟩
      rw [Finset.mem_singleton.mp hx]
      exact M.preorder.le_refl a

/-- Promotion candidate set `C` in Algorithm 5 (`main.tex:667-669`): takes `C₀ := minElements M N`,
and if `|C₀| = 1`, adjoins `minElements M (N \ C₀)` so that `|C| ≥ 2` whenever `|N| ≥ 2`. -/
noncomputable def promotionCandidates {α : Type*} (M : PseudoMetricSubsetSpace α)
    (N : Finset α) : Finset α := by
  classical
  let C := minElements M N
  exact if C.card = 1 then C ∪ minElements M (N \ C) else C

/-- Every promotion candidate belongs to `N`. -/
theorem promotionCandidates_subset {α : Type*} (M : PseudoMetricSubsetSpace α) (N : Finset α) :
    promotionCandidates M N ⊆ N := by
  classical
  unfold promotionCandidates
  dsimp only
  split_ifs with h
  · exact Finset.union_subset (minElements_subset M N)
      ((minElements_subset M (N \ minElements M N)).trans Finset.sdiff_subset)
  · exact minElements_subset M N

/-- Verification of line 668 of `alg:promote` (`// make sure |C| ≥ 2`): whenever `|N| ≥ 2`, the
candidate set `promotionCandidates M N` has cardinality at least `2`. -/
theorem two_le_card_promotionCandidates {α : Type*} (M : PseudoMetricSubsetSpace α)
    {N : Finset α} (hcard : 2 ≤ N.card) :
    2 ≤ (promotionCandidates M N).card := by
  classical
  have hNne : N.Nonempty := Finset.card_pos.mp (by omega)
  have hCne : (minElements M N).Nonempty := minElements_nonempty M hNne
  have hCpos : 1 ≤ (minElements M N).card := Finset.card_pos.mpr hCne
  unfold promotionCandidates
  dsimp only
  split_ifs with h1
  · have hdiff_card : 1 ≤ (N \ minElements M N).card := by
      have hsub := minElements_subset M N
      rw [Finset.card_sdiff_of_subset hsub]
      omega
    have hdiff_ne : (N \ minElements M N).Nonempty := Finset.card_pos.mp (by omega)
    have hC2_ne : (minElements M (N \ minElements M N)).Nonempty :=
      minElements_nonempty M hdiff_ne
    have hdisj : Disjoint (minElements M N) (minElements M (N \ minElements M N)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hmem := (mem_minElements.mp hx2).1
      exact (Finset.mem_sdiff.mp hmem).2 hx1
    rw [Finset.card_union_of_disjoint hdisj]
    have hC2_pos : 1 ≤ (minElements M (N \ minElements M N)).card := Finset.card_pos.mpr hC2_ne
    omega
  · omega

/-- Every pair of promotion candidates `(O_a, O_b)` from `promotionCandidates M N` has a nonempty
common upper-bound set `upperBounds M N O_a O_b` inside `N`, guaranteeing that `realVirtualDist`
and `virtualOverlap` are well-defined finite real numbers for every candidate pair in
Algorithm 5 (`alg:promote`). -/
theorem upperBounds_nonempty_of_mem_promotionCandidates {α : Type*}
    (M : PseudoMetricSubsetSpace α) {N : Finset α} {O_a O_b : α}
    (ha : O_a ∈ promotionCandidates M N) (hb : O_b ∈ promotionCandidates M N) :
    (upperBounds M N O_a O_b).Nonempty := by
  classical
  have haN : O_a ∈ N := promotionCandidates_subset M N ha
  have hbN : O_b ∈ N := promotionCandidates_subset M N hb
  unfold promotionCandidates at ha hb
  dsimp only at ha hb
  split_ifs at ha hb with h1
  · rcases Finset.mem_union.mp ha with ha1 | ha2 <;>
    rcases Finset.mem_union.mp hb with hb1 | hb2
    · exact ⟨O_a, mem_upperBounds.mpr ⟨haN, M.preorder.le_refl O_a,
        (mem_minElements.mp hb1).2 O_a haN⟩⟩
    · exact ⟨O_b, mem_upperBounds.mpr ⟨hbN, (mem_minElements.mp ha1).2 O_b hbN,
        M.preorder.le_refl O_b⟩⟩
    · exact ⟨O_a, mem_upperBounds.mpr ⟨haN, M.preorder.le_refl O_a,
        (mem_minElements.mp hb1).2 O_a haN⟩⟩
    · have ha_diff : O_a ∈ N \ minElements M N := (mem_minElements.mp ha2).1
      exact ⟨O_a, mem_upperBounds.mpr ⟨haN, M.preorder.le_refl O_a,
        (mem_minElements.mp hb2).2 O_a ha_diff⟩⟩
  · exact ⟨O_a, mem_upperBounds.mpr ⟨haN, M.preorder.le_refl O_a,
      (mem_minElements.mp hb).2 O_a haN⟩⟩

/-- Strict-order preservation of `partition` under promotion from `promotionCandidates`
(`main.tex:685-688`): if `O₁, O₂ ∈ promotionCandidates M N` with at least one of `O₁, O₂`
globally minimal in `N` (automatically true unless `|C₀| = 1` and both lie in `C \ C₀`),
`O₁ ≠ O₂`, and `0 < d(O₂, O₁)`, then every element of `N₁` satisfies `O₁ ⊑ x` and every element
of `N₂` satisfies `O₂ ⊑ x`. -/
theorem partition_preserves_order_of_candidates {α : Type*}
    (M : PseudoMetricSubsetSpace α) {N : Finset α} {O₁ O₂ : α}
    (h1 : O₁ ∈ promotionCandidates M N) (h2 : O₂ ∈ promotionCandidates M N)
    (hmin : O₁ ∈ minElements M N ∨ O₂ ∈ minElements M N)
    (hpos : 0 < M.dist O₂ O₁) :
    (∀ x ∈ (partition M N O₁ O₂).1, M.le O₁ x) ∧
    (∀ x ∈ (partition M N O₁ O₂).2, M.le O₂ x) := by
  classical
  unfold promotionCandidates at h1 h2
  dsimp only at h1 h2
  split_ifs at h1 h2 with hcard1
  · obtain ⟨m, hm_eq⟩ := Finset.card_eq_one.mp hcard1
    have hC1 : ∀ z, z ∈ minElements M N ↔ z = m := by
      intro z; rw [hm_eq, Finset.mem_singleton]
    constructor
    · intro x hx
      obtain ⟨hxN, hxlt⟩ := mem_partition_fst.mp hx
      rcases Finset.mem_union.mp h1 with h1m | h1s
      · exact (mem_minElements.mp h1m).2 x hxN
      · have hO1_ne_m : O₁ ≠ m := fun heq ↦
          (Finset.mem_sdiff.mp (mem_minElements.mp h1s).1).2 ((hC1 O₁).mpr heq)
        have hO2_m : O₂ = m := by
          rcases hmin with h1m | h2m
          · exact (hO1_ne_m ((hC1 O₁).mp h1m)).elim
          · exact (hC1 O₂).mp h2m
        have hx_ne_m : x ≠ m := by
          intro hxm
          subst hxm
          rw [← hO2_m, M.dist_self] at hxlt
          linarith [M.dist_nonneg O₁ O₂]
        have hx_diff : x ∈ N \ minElements M N :=
          Finset.mem_sdiff.mpr ⟨hxN, fun hxm ↦ hx_ne_m ((hC1 x).mp hxm)⟩
        exact (mem_minElements.mp h1s).2 x hx_diff
    · intro x hx
      obtain ⟨hxN, hxnotlt⟩ := mem_partition_snd.mp hx
      rcases Finset.mem_union.mp h2 with h2m | h2s
      · exact (mem_minElements.mp h2m).2 x hxN
      · have hO2_ne_m : O₂ ≠ m := fun heq ↦
          (Finset.mem_sdiff.mp (mem_minElements.mp h2s).1).2 ((hC1 O₂).mpr heq)
        have hO1_m : O₁ = m := by
          rcases hmin with h1m | h2m
          · exact (hC1 O₁).mp h1m
          · exact (hO2_ne_m ((hC1 O₂).mp h2m)).elim
        have hx_ne_m : x ≠ m := by
          intro hxm
          subst hxm
          apply hxnotlt
          rw [← hO1_m, M.dist_self]
          exact hpos
        have hx_diff : x ∈ N \ minElements M N :=
          Finset.mem_sdiff.mpr ⟨hxN, fun hxm ↦ hx_ne_m ((hC1 x).mp hxm)⟩
        exact (mem_minElements.mp h2s).2 x hx_diff
  · constructor
    · intro x hx
      exact (mem_minElements.mp h1).2 x (mem_partition_fst.mp hx).1
    · intro x hx
      exact (mem_minElements.mp h2).2 x (mem_partition_snd.mp hx).1

/-- Specialization of `partition_preserves_order_of_candidates` to any literal
`MetricSubsetSpace`: the strict positivity `0 < d(O₂, O₁)` holds automatically from `O₁ ≠ O₂`
by axiom `S₂`. -/
theorem partition_preserves_order_of_metricSubsetSpace {α : Type*}
    (M : MetricSubsetSpace α) {N : Finset α} {O₁ O₂ : α}
    (h1 : O₁ ∈ promotionCandidates M.toPseudoMetricSubsetSpace N)
    (h2 : O₂ ∈ promotionCandidates M.toPseudoMetricSubsetSpace N)
    (hmin : O₁ ∈ minElements M.toPseudoMetricSubsetSpace N ∨
      O₂ ∈ minElements M.toPseudoMetricSubsetSpace N)
    (hne : O₁ ≠ O₂) :
    (∀ x ∈ (partition M.toPseudoMetricSubsetSpace N O₁ O₂).1, M.le O₁ x) ∧
    (∀ x ∈ (partition M.toPseudoMetricSubsetSpace N O₁ O₂).2, M.le O₂ x) := by
  have hpos : 0 < M.dist O₂ O₁ := by
    have hnn := M.dist_nonneg O₂ O₁
    have hne0 : M.dist O₂ O₁ ≠ 0 := fun h0 ↦ hne (M.eq_of_dist_eq_zero h0).symm
    exact lt_of_le_of_ne hnn hne0.symm
  exact partition_preserves_order_of_candidates M.toPseudoMetricSubsetSpace h1 h2 hmin hpos

/-- Admissible candidate pairs `(O_a, O_b)` in Algorithm 5 (`alg:promote`, `main.tex:671-675`):
distinct promotion candidates `O_a ≠ O_b`, with `O_a` or `O_b` globally minimal in `N` (ensuring
the unique global minimum is promoted when `|C₀| = 1`), and when `allowLargeNodes = true`,
excluding degenerate partitions with `|N_a| ≤ 1` or `|N_b| ≤ 1`. -/
noncomputable def admissiblePromoPairs {α : Type*} (M : PseudoMetricSubsetSpace α)
    (N : Finset α) (allowLargeNodes : Bool) : Finset (α × α) := by
  classical
  let C := promotionCandidates M N
  exact (C ×ˢ C).filter fun p ↦
    p.1 ≠ p.2 ∧
    (p.1 ∈ minElements M N ∨ p.2 ∈ minElements M N) ∧
    (allowLargeNodes = false ∨
      (1 < (partition M N p.1 p.2).1.card ∧ 1 < (partition M N p.1 p.2).2.card))

/-- Algorithm 5 (`alg:promote`, `main.tex:663-682`): selects an admissible pair `(O₁, O₂)`
minimizing virtual overlap `r(O_a) + r(O_b) - v_N(O_a, O_b)`, or returns `none` if no admissible
pair exists (triggering `return false` in `alg:split`, `main.tex:585-586`). -/
noncomputable def promote {α : Type*} (M : PseudoMetricSubsetSpace α)
    (N : Finset α) (radiusOf : α → Finset α → ℝ) (allowLargeNodes : Bool) :
    Option (α × α) := by
  classical
  let P := admissiblePromoPairs M N allowLargeNodes
  exact if hP : P.Nonempty then
    let score : α × α → ℝ := fun p ↦
      if hp : p ∈ P then
        let h1 : p.1 ∈ promotionCandidates M N :=
          (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
        let h2 : p.2 ∈ promotionCandidates M N :=
          (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
        let hne := upperBounds_nonempty_of_mem_promotionCandidates M h1 h2
        let part := partition M N p.1 p.2
        virtualOverlap M N p.1 p.2 (radiusOf p.1 part.1) (radiusOf p.2 part.2) hne
      else 0
    some (Finset.exists_mem_eq_inf' hP score).choose
  else none

/-- Optimality specification of Algorithm 5 (`alg:promote`, `main.tex:676-679`): whenever `promote`
returns `some (O₁, O₂)`, `(O₁, O₂)` is admissible and attains the minimum virtual overlap among
all admissible promotion pairs. -/
theorem promote_spec {α : Type*} (M : PseudoMetricSubsetSpace α)
    (N : Finset α) (radiusOf : α → Finset α → ℝ) (allowLargeNodes : Bool)
    {O₁ O₂ : α} (hres : promote M N radiusOf allowLargeNodes = some (O₁, O₂)) :
    (O₁, O₂) ∈ admissiblePromoPairs M N allowLargeNodes ∧
    ∀ p ∈ admissiblePromoPairs M N allowLargeNodes,
      ∀ (h1 : O₁ ∈ promotionCandidates M N) (h2 : O₂ ∈ promotionCandidates M N)
        (hp1 : p.1 ∈ promotionCandidates M N) (hp2 : p.2 ∈ promotionCandidates M N),
      virtualOverlap M N O₁ O₂
        (radiusOf O₁ (partition M N O₁ O₂).1) (radiusOf O₂ (partition M N O₁ O₂).2)
        (upperBounds_nonempty_of_mem_promotionCandidates M h1 h2) ≤
      virtualOverlap M N p.1 p.2
        (radiusOf p.1 (partition M N p.1 p.2).1) (radiusOf p.2 (partition M N p.1 p.2).2)
        (upperBounds_nonempty_of_mem_promotionCandidates M hp1 hp2) := by
  classical
  unfold promote at hres
  dsimp only at hres
  split_ifs at hres with hP
  · injection hres with hpair
    set score : α × α → ℝ := fun p ↦
      if hp : p ∈ admissiblePromoPairs M N allowLargeNodes then
        let h1 : p.1 ∈ promotionCandidates M N :=
          (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
        let h2 : p.2 ∈ promotionCandidates M N :=
          (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
        let hne := upperBounds_nonempty_of_mem_promotionCandidates M h1 h2
        let part := partition M N p.1 p.2
        virtualOverlap M N p.1 p.2 (radiusOf p.1 part.1) (radiusOf p.2 part.2) hne
      else 0
    have hspec := (Finset.exists_mem_eq_inf' hP score).choose_spec
    rw [hpair] at hspec
    refine ⟨hspec.1, fun p hp h1 h2 hp1 hp2 ↦ ?_⟩
    have hle : score (O₁, O₂) ≤ score p := by
      rw [← hspec.2]
      exact Finset.inf'_le score hp
    have hscore1 : score (O₁, O₂) =
        virtualOverlap M N O₁ O₂
          (radiusOf O₁ (partition M N O₁ O₂).1) (radiusOf O₂ (partition M N O₁ O₂).2)
          (upperBounds_nonempty_of_mem_promotionCandidates M h1 h2) := by
      simp only [score, hspec.1, ↓reduceDIte]
    have hscore2 : score p =
        virtualOverlap M N p.1 p.2
          (radiusOf p.1 (partition M N p.1 p.2).1) (radiusOf p.2 (partition M N p.1 p.2).2)
          (upperBounds_nonempty_of_mem_promotionCandidates M hp1 hp2) := by
      simp only [score, hp, ↓reduceDIte]
    linarith

/-! ### Algorithms 2 and 3: Radius Recomputation, Split, and Insert (`main.tex:546-591`) -/

namespace SuperMTree

variable {α : Type*}

/-- Updates the stored `parentDist` of every direct child entry of a SuperM-Tree node to its
distance from a new parent routing object `O` (`alg:insert`, `main.tex:558-559`). -/
def updateParentDist (M : PseudoMetricSubsetSpace α) (O : α) : SuperMTree α → SuperMTree α
  | .leaf entries => .leaf (entries.map fun e ↦ { e with parentDist := M.dist O e.obj })
  | .internal entries => .internal (entries.map fun e ↦ { e with parentDist := M.dist O e.obj })

/-- Updating `parentDist` does not change the indexed objects stored in a SuperM-Tree. -/
@[simp]
theorem updateParentDist_objects (M : PseudoMetricSubsetSpace α) (O : α) (t : SuperMTree α) :
    (updateParentDist M O t).objects = t.objects := by
  cases t with
  | leaf entries =>
    simp [updateParentDist, objects_leaf]
  | internal entries =>
    simp [updateParentDist, objects_internal, List.flatMap_map]

/-- Updating `parentDist` preserves balancedness. -/
theorem updateParentDist_isBalanced (M : PseudoMetricSubsetSpace α) (O : α)
    {t : SuperMTree α} {h : ℕ} (hb : IsBalanced t h) :
    IsBalanced (updateParentDist M O t) h := by
  cases t with
  | leaf entries => simpa [updateParentDist, isBalanced_leaf_iff] using hb
  | internal entries =>
    rw [isBalanced_internal_iff] at hb
    rw [updateParentDist, isBalanced_internal_iff]
    obtain ⟨h', hh, hch⟩ := hb
    refine ⟨h', hh, fun e he ↦ ?_⟩
    simp only [List.mem_map] at he
    obtain ⟨e₀, he₀, rfl⟩ := he
    exact hch e₀ he₀

/-- Updating `parentDist` preserves `HasNonemptyInternals`. -/
theorem updateParentDist_hasNonemptyInternals (M : PseudoMetricSubsetSpace α) (O : α)
    {t : SuperMTree α} (hne : HasNonemptyInternals t) :
    HasNonemptyInternals (updateParentDist M O t) := by
  cases t with
  | leaf entries => exact hasNonemptyInternals_leaf _
  | internal entries =>
    rw [hasNonemptyInternals_internal_iff] at hne
    rw [updateParentDist, hasNonemptyInternals_internal_iff]
    refine ⟨by simp [hne.1], fun e he ↦ ?_⟩
    simp only [List.mem_map] at he
    obtain ⟨e₀, he₀, rfl⟩ := he
    exact hne.2 e₀ he₀

/-- Covering radius recomputation (`alg:insert`, `main.tex:560`):
`r(O) := max_{O_c ∈ T(O)} { d(O, O_c) + r(O_c) }` (with `r(O_c) = 0` for leaf entries). -/
def recomputeRadius (M : PseudoMetricSubsetSpace α) (O : α) : SuperMTree α → ℝ
  | .leaf entries => entries.foldl (fun acc e ↦ max acc (M.dist O e.obj)) 0
  | .internal entries => entries.foldl (fun acc e ↦ max acc (M.dist O e.obj + e.radius)) 0

/-- Private helper: `foldl (fun acc x ↦ max acc (f x)) init l` is at least `init` and at least
`f x` for every `x ∈ l`. -/
private lemma foldl_max_ge_init {β : Type*} (f : β → ℝ) :
    ∀ (l : List β) (init : ℝ), init ≤ l.foldl (fun acc x ↦ max acc (f x)) init
  | [], _ => le_rfl
  | a :: l, init =>
      le_trans (le_max_left init (f a)) (foldl_max_ge_init f l (max init (f a)))

/-- Private helper: every element `x ∈ l` has `f x ≤ foldl max init l`. -/
private lemma le_foldl_max_of_mem {β : Type*} (f : β → ℝ) :
    ∀ (l : List β) (init : ℝ) {x : β}, x ∈ l →
      f x ≤ l.foldl (fun acc y ↦ max acc (f y)) init
  | [], _, _, hx => (List.not_mem_nil hx).elim
  | a :: l, init, x, hx => by
      rcases List.mem_cons.mp hx with rfl | hxl
      · exact le_trans (le_max_right init (f x)) (foldl_max_ge_init f l _)
      · exact le_foldl_max_of_mem f l (max init (f a)) hxl

/-- `recomputeRadius` is always nonnegative. -/
theorem recomputeRadius_nonneg (M : PseudoMetricSubsetSpace α) (O : α) (t : SuperMTree α) :
    0 ≤ recomputeRadius M O t := by
  cases t with
  | leaf entries => exact foldl_max_ge_init (fun e : LeafEntry α ↦ M.dist O e.obj) entries 0
  | internal entries =>
    exact foldl_max_ge_init
      (fun e : RoutingEntry α (SuperMTree α) ↦ M.dist O e.obj + e.radius) entries 0

/-- Direct top-level object list of a SuperM-Tree node (leaf objects for a leaf, routing objects
for an internal node). -/
def topObjects : SuperMTree α → List α
  | .leaf entries => entries.map LeafEntry.obj
  | .internal entries => entries.map RoutingEntry.obj

/-- Soundness of the radius recomputation and parent-distance update in Algorithm 2 (`alg:insert`,
`main.tex:558-560`): if `t` is valid (ignoring any previous parent) and `O ⊑ c` for every direct
entry `c` in `t.topObjects`, then:
1. `updateParentDist M O t` is valid under parent `some O`, and
2. every indexed object `x ∈ t.objects` satisfies `O ⊑ x` and `d(O, x) ≤ recomputeRadius M O t`. -/
theorem recomputeRadius_covers {M : PseudoMetricSubsetSpace α} {O : α} {t : SuperMTree α}
    (hval : IsValid M none t) (hord : ∀ c ∈ t.topObjects, M.le O c) :
    IsValid M (some O) (updateParentDist M O t) ∧
    ∀ x ∈ t.objects, M.le O x ∧ M.dist O x ≤ recomputeRadius M O t := by
  cases t with
  | leaf entries =>
    constructor
    · rw [updateParentDist, isValid_leaf_iff]
      intro e he p hp
      injection hp with hEq
      subst hEq
      simp only [List.mem_map] at he
      obtain ⟨e₀, he₀, rfl⟩ := he
      exact ⟨hord e₀.obj (List.mem_map.mpr ⟨e₀, he₀, rfl⟩), rfl⟩
    · intro x hx
      obtain ⟨e₀, he₀, rfl⟩ := mem_objects_leaf.mp hx
      refine ⟨hord e₀.obj (List.mem_map.mpr ⟨e₀, he₀, rfl⟩), ?_⟩
      exact le_foldl_max_of_mem (fun e : LeafEntry α ↦ M.dist O e.obj) entries 0 he₀
  | internal entries =>
    have hval' := isValid_internal_iff.mp hval
    constructor
    · rw [updateParentDist, isValid_internal_iff]
      intro e he
      simp only [List.mem_map] at he
      obtain ⟨e₀, he₀, rfl⟩ := he
      obtain ⟨hr, _, hcov, hch⟩ := hval' e₀ he₀
      refine ⟨hr, ?_, hcov, hch⟩
      intro p hp
      injection hp with hEq
      subst hEq
      exact ⟨hord e₀.obj (List.mem_map.mpr ⟨e₀, he₀, rfl⟩), rfl⟩
    · intro x hx
      obtain ⟨e₀, he₀, hx_ch⟩ := mem_objects_internal.mp hx
      obtain ⟨_, _, hcov, _⟩ := hval' e₀ he₀
      obtain ⟨hord_ex, hdist_ex⟩ := hcov x hx_ch
      have hord_Oe : M.le O e₀.obj := hord e₀.obj (List.mem_map.mpr ⟨e₀, he₀, rfl⟩)
      refine ⟨M.preorder.le_trans hord_Oe hord_ex, ?_⟩
      have htri : M.dist O x ≤ M.dist O e₀.obj + M.dist e₀.obj x :=
        M.dist_triangle hord_Oe hord_ex
      have hrad : M.dist O e₀.obj + e₀.radius ≤ recomputeRadius M O (.internal entries) :=
        le_foldl_max_of_mem
          (fun e : RoutingEntry α (SuperMTree α) ↦ M.dist O e.obj + e.radius) entries 0 he₀
      linarith

/-- Algorithm 3 (`alg:split`, `main.tex:578-591`) on a leaf node: given two promoted routing
objects `(O₁, O₂)`, partitions the leaf entries by generalized hyperplane (`alg:partition`) and
builds two routing entries covering the two resulting leaf nodes. -/
noncomputable def splitLeafEntries (M : PseudoMetricSubsetSpace α)
    (parent : Option α) (entries : List (LeafEntry α)) (O₁ O₂ : α) :
    RoutingEntry α (SuperMTree α) × RoutingEntry α (SuperMTree α) := by
  classical
  let e₁ := entries.filter fun e ↦ M.dist O₁ e.obj < M.dist O₂ e.obj
  let e₂ := entries.filter fun e ↦ ¬ M.dist O₁ e.obj < M.dist O₂ e.obj
  let t₁ := updateParentDist M O₁ (.leaf e₁)
  let t₂ := updateParentDist M O₂ (.leaf e₂)
  let r₁ : RoutingEntry α (SuperMTree α) :=
    { obj := O₁
      radius := recomputeRadius M O₁ (.leaf e₁)
      parentDist := parent.elim 0 (fun p ↦ M.dist p O₁)
      child := t₁ }
  let r₂ : RoutingEntry α (SuperMTree α) :=
    { obj := O₂
      radius := recomputeRadius M O₂ (.leaf e₂)
      parentDist := parent.elim 0 (fun p ↦ M.dist p O₂)
      child := t₂ }
  exact (r₁, r₂)

/-- Validity and object-set preservation for splitting a leaf node (`alg:split`,
`main.tex:578-591`): if `(O₁, O₂)` respects the preorder on the two partitioned blocks (and
`p ⊑ O₁, O₂` if `parent = some p`), then the resulting two-entry internal node is valid, balanced
of height `1`, and stores the exact same set of indexed objects. -/
theorem splitLeafEntries_valid {M : PseudoMetricSubsetSpace α} {parent : Option α}
    {entries : List (LeafEntry α)} {O₁ O₂ : α}
    (hpar₁ : ∀ p, parent = some p → M.le p O₁)
    (hpar₂ : ∀ p, parent = some p → M.le p O₂)
    (hord₁ : ∀ e ∈ entries, M.dist O₁ e.obj < M.dist O₂ e.obj → M.le O₁ e.obj)
    (hord₂ : ∀ e ∈ entries, ¬ M.dist O₁ e.obj < M.dist O₂ e.obj → M.le O₂ e.obj) :
    let pair := splitLeafEntries M parent entries O₁ O₂
    let node : SuperMTree α := .internal [pair.1, pair.2]
    IsValid M parent node ∧
    IsBalanced node 1 ∧
    ∀ x, x ∈ node.objects ↔ x ∈ (SuperMTree.leaf entries).objects := by
  classical
  dsimp only [splitLeafEntries]
  set e₁ := entries.filter fun e ↦ M.dist O₁ e.obj < M.dist O₂ e.obj
  set e₂ := entries.filter fun e ↦ ¬ M.dist O₁ e.obj < M.dist O₂ e.obj
  have hval₁ : IsValid M none (.leaf e₁) := by
    rw [isValid_leaf_iff]; intro _ _ _ hp; cases hp
  have hval₂ : IsValid M none (.leaf e₂) := by
    rw [isValid_leaf_iff]; intro _ _ _ hp; cases hp
  have htop₁ : ∀ c ∈ (SuperMTree.leaf e₁).topObjects, M.le O₁ c := by
    intro c hc
    simp only [topObjects, List.mem_map] at hc
    obtain ⟨e, he, rfl⟩ := hc
    simp only [e₁, List.mem_filter, decide_eq_true_eq] at he
    exact hord₁ e he.1 he.2
  have htop₂ : ∀ c ∈ (SuperMTree.leaf e₂).topObjects, M.le O₂ c := by
    intro c hc
    simp only [topObjects, List.mem_map] at hc
    obtain ⟨e, he, rfl⟩ := hc
    simp only [e₂, List.mem_filter, decide_eq_true_eq] at he
    exact hord₂ e he.1 he.2
  obtain ⟨hch₁, hcov₁⟩ := recomputeRadius_covers hval₁ htop₁
  obtain ⟨hch₂, hcov₂⟩ := recomputeRadius_covers hval₂ htop₂
  refine ⟨?_, ?_, ?_⟩
  · rw [isValid_internal_iff]
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · refine ⟨recomputeRadius_nonneg M O₁ (.leaf e₁), ?_, ?_, hch₁⟩
      · intro p hp; subst hp; exact ⟨hpar₁ p rfl, rfl⟩
      · intro x hx; rw [updateParentDist_objects] at hx; exact hcov₁ x hx
    · refine ⟨recomputeRadius_nonneg M O₂ (.leaf e₂), ?_, ?_, hch₂⟩
      · intro p hp; subst hp; exact ⟨hpar₂ p rfl, rfl⟩
      · intro x hx; rw [updateParentDist_objects] at hx; exact hcov₂ x hx
  · rw [isBalanced_internal_iff]
    refine ⟨0, rfl, fun r hr ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> simp [updateParentDist, isBalanced_leaf_iff]
  · intro x
    rw [mem_objects_internal, mem_objects_leaf]
    constructor
    · rintro ⟨r, hr, hx⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [updateParentDist_objects, mem_objects_leaf] at hx
        obtain ⟨e, he, rfl⟩ := hx
        exact ⟨e, (List.mem_filter.mp he).1, rfl⟩
      · rw [updateParentDist_objects, mem_objects_leaf] at hx
        obtain ⟨e, he, rfl⟩ := hx
        exact ⟨e, (List.mem_filter.mp he).1, rfl⟩
    · rintro ⟨e, he, rfl⟩
      by_cases hlt : M.dist O₁ e.obj < M.dist O₂ e.obj
      · refine ⟨_, List.mem_cons_self, ?_⟩
        rw [updateParentDist_objects, mem_objects_leaf]
        exact ⟨e, List.mem_filter.mpr ⟨he, decide_eq_true hlt⟩, rfl⟩
      · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
        rw [updateParentDist_objects, mem_objects_leaf]
        exact ⟨e, List.mem_filter.mpr ⟨he, decide_eq_true hlt⟩, rfl⟩

/-- Algorithm 3 (`alg:split`, `main.tex:578-591`) on an internal node: partitions the routing
entries by generalized hyperplane and constructs two parent routing entries covering the two
resulting internal nodes. -/
noncomputable def splitInternalEntries (M : PseudoMetricSubsetSpace α)
    (parent : Option α) (entries : List (RoutingEntry α (SuperMTree α))) (O₁ O₂ : α) :
    RoutingEntry α (SuperMTree α) × RoutingEntry α (SuperMTree α) := by
  classical
  let e₁ := entries.filter fun e ↦ M.dist O₁ e.obj < M.dist O₂ e.obj
  let e₂ := entries.filter fun e ↦ ¬ M.dist O₁ e.obj < M.dist O₂ e.obj
  let t₁ := updateParentDist M O₁ (.internal e₁)
  let t₂ := updateParentDist M O₂ (.internal e₂)
  let r₁ : RoutingEntry α (SuperMTree α) :=
    { obj := O₁
      radius := recomputeRadius M O₁ (.internal e₁)
      parentDist := parent.elim 0 (fun p ↦ M.dist p O₁)
      child := t₁ }
  let r₂ : RoutingEntry α (SuperMTree α) :=
    { obj := O₂
      radius := recomputeRadius M O₂ (.internal e₂)
      parentDist := parent.elim 0 (fun p ↦ M.dist p O₂)
      child := t₂ }
  exact (r₁, r₂)

/-- Validity, balancedness, and object-set preservation for splitting an internal node
(`alg:split`, `main.tex:578-591`). -/
theorem splitInternalEntries_valid {M : PseudoMetricSubsetSpace α} {parent : Option α}
    {entries : List (RoutingEntry α (SuperMTree α))} {O₁ O₂ : α} {h : ℕ}
    (hval : IsValid M none (.internal entries))
    (hbal : IsBalanced (.internal entries) h)
    (hpar₁ : ∀ p, parent = some p → M.le p O₁)
    (hpar₂ : ∀ p, parent = some p → M.le p O₂)
    (hord₁ : ∀ e ∈ entries, M.dist O₁ e.obj < M.dist O₂ e.obj → M.le O₁ e.obj)
    (hord₂ : ∀ e ∈ entries, ¬ M.dist O₁ e.obj < M.dist O₂ e.obj → M.le O₂ e.obj) :
    let pair := splitInternalEntries M parent entries O₁ O₂
    let node : SuperMTree α := .internal [pair.1, pair.2]
    IsValid M parent node ∧
    IsBalanced node (h + 1) ∧
    ∀ x, x ∈ node.objects ↔ x ∈ (SuperMTree.internal entries).objects := by
  classical
  dsimp only [splitInternalEntries]
  set e₁ := entries.filter fun e ↦ M.dist O₁ e.obj < M.dist O₂ e.obj
  set e₂ := entries.filter fun e ↦ ¬ M.dist O₁ e.obj < M.dist O₂ e.obj
  have hval_all := isValid_internal_iff.mp hval
  have hval₁ : IsValid M none (.internal e₁) := by
    rw [isValid_internal_iff]
    intro e he
    exact hval_all e (List.mem_filter.mp he).1
  have hval₂ : IsValid M none (.internal e₂) := by
    rw [isValid_internal_iff]
    intro e he
    exact hval_all e (List.mem_filter.mp he).1
  have htop₁ : ∀ c ∈ (SuperMTree.internal e₁).topObjects, M.le O₁ c := by
    intro c hc
    simp only [topObjects, List.mem_map] at hc
    obtain ⟨e, he, rfl⟩ := hc
    simp only [e₁, List.mem_filter, decide_eq_true_eq] at he
    exact hord₁ e he.1 he.2
  have htop₂ : ∀ c ∈ (SuperMTree.internal e₂).topObjects, M.le O₂ c := by
    intro c hc
    simp only [topObjects, List.mem_map] at hc
    obtain ⟨e, he, rfl⟩ := hc
    simp only [e₂, List.mem_filter, decide_eq_true_eq] at he
    exact hord₂ e he.1 he.2
  obtain ⟨hch₁, hcov₁⟩ := recomputeRadius_covers hval₁ htop₁
  obtain ⟨hch₂, hcov₂⟩ := recomputeRadius_covers hval₂ htop₂
  have hbal' := isBalanced_internal_iff.mp hbal
  obtain ⟨h', hh', hch_bal⟩ := hbal'
  refine ⟨?_, ?_, ?_⟩
  · rw [isValid_internal_iff]
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · refine ⟨recomputeRadius_nonneg M O₁ (.internal e₁), ?_, ?_, hch₁⟩
      · intro p hp; subst hp; exact ⟨hpar₁ p rfl, rfl⟩
      · intro x hx; rw [updateParentDist_objects] at hx; exact hcov₁ x hx
    · refine ⟨recomputeRadius_nonneg M O₂ (.internal e₂), ?_, ?_, hch₂⟩
      · intro p hp; subst hp; exact ⟨hpar₂ p rfl, rfl⟩
      · intro x hx; rw [updateParentDist_objects] at hx; exact hcov₂ x hx
  · rw [isBalanced_internal_iff]
    refine ⟨h, rfl, fun r hr ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · dsimp only
      refine updateParentDist_isBalanced M O₁ ?_
      rw [isBalanced_internal_iff]
      exact ⟨h', hh', fun e he ↦ hch_bal e (List.mem_filter.mp he).1⟩
    · dsimp only
      refine updateParentDist_isBalanced M O₂ ?_
      rw [isBalanced_internal_iff]
      exact ⟨h', hh', fun e he ↦ hch_bal e (List.mem_filter.mp he).1⟩
  · intro x
    rw [mem_objects_internal, mem_objects_internal]
    constructor
    · rintro ⟨r, hr, hx⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [updateParentDist_objects, mem_objects_internal] at hx
        obtain ⟨e, he, hxe⟩ := hx
        exact ⟨e, (List.mem_filter.mp he).1, hxe⟩
      · rw [updateParentDist_objects, mem_objects_internal] at hx
        obtain ⟨e, he, hxe⟩ := hx
        exact ⟨e, (List.mem_filter.mp he).1, hxe⟩
    · rintro ⟨e, he, hxe⟩
      by_cases hlt : M.dist O₁ e.obj < M.dist O₂ e.obj
      · refine ⟨_, List.mem_cons_self, ?_⟩
        rw [updateParentDist_objects, mem_objects_internal]
        exact ⟨e, List.mem_filter.mpr ⟨he, decide_eq_true hlt⟩, hxe⟩
      · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
        rw [updateParentDist_objects, mem_objects_internal]
        exact ⟨e, List.mem_filter.mpr ⟨he, decide_eq_true hlt⟩, hxe⟩

/-- Symmetric insertion navigation distance used to pick the closest routing object in
Algorithm 2 (`alg:insert`, `main.tex:553-554`): `d(O_r, O)` if `O_r ⊑ O`, else `d(O, O_r)`. -/
noncomputable def insertNavDist (M : PseudoMetricSubsetSpace α) (O_r O : α) : ℝ := by
  classical
  exact if M.le O_r O then M.dist O_r O else M.dist O O_r

/-- Index of a routing entry minimizing `insertNavDist` in a nonempty list (`main.tex:553-554`). -/
noncomputable def nearestRoutingIdx (M : PseudoMetricSubsetSpace α) (O : α) :
    List (RoutingEntry α (SuperMTree α)) → ℕ
  | [] => 0
  | [_] => 0
  | e :: e' :: rest =>
      let idx := nearestRoutingIdx M O (e' :: rest)
      let best := (e' :: rest).getD idx e'
      if insertNavDist M e.obj O ≤ insertNavDist M best.obj O then 0 else idx + 1

/-- `nearestRoutingIdx` is strictly less than the length of any nonempty list. -/
theorem nearestRoutingIdx_lt (M : PseudoMetricSubsetSpace α) (O : α) :
    ∀ {l : List (RoutingEntry α (SuperMTree α))}, l ≠ [] → nearestRoutingIdx M O l < l.length
  | [], h => (h rfl).elim
  | [_], _ => by simp [nearestRoutingIdx]
  | e :: e' :: rest, _ => by
      have ih := nearestRoutingIdx_lt M O (l := e' :: rest) (List.cons_ne_nil _ _)
      unfold nearestRoutingIdx
      dsimp only
      split_ifs <;> simp only [List.length_cons] at ih ⊢ <;> omega

/-- Private helper: any element of `l.set idx a` is either an element of `l` or equals `a`. -/
private lemma mem_of_mem_set {β : Type*} {l : List β} {idx : ℕ} {a x : β}
    (hx : x ∈ l.set idx a) : x ∈ l ∨ x = a := by
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hx
  by_cases hki : k = idx
  · subst hki
    rw [List.getElem_set_self] at hget
    exact Or.inr hget.symm
  · have hkl : k < l.length := by rwa [List.length_set] at hk
    rw [List.getElem_set_ne (Ne.symm hki)] at hget
    exact Or.inl (hget ▸ List.getElem_mem hkl)

/-- Private helper: `a ∈ l.set idx a` whenever `idx < l.length`. -/
private lemma mem_set_self {β : Type*} {l : List β} {idx : ℕ} {a : β}
    (h : idx < l.length) : a ∈ l.set idx a := by
  have h' : idx < (l.set idx a).length := by rwa [List.length_set]
  have hmem : (l.set idx a)[idx]'h' ∈ l.set idx a := List.getElem_mem h'
  rwa [List.getElem_set_self] at hmem

/-- Algorithm 2 (`alg:insert`, `main.tex:546-565`, core insertion descent):
* At a leaf node, inserts `O`;
* At an internal node, selects the routing entry `O_r` minimizing `insertNavDist` (`main.tex:553`),
  recursively inserts `O` into `T(O_r)`, and then either expands `r(O_r) := max(r(O_r), d(O_r, O))`
  (when `O_r ⊑ O`, `main.tex:543`) or exchanges `O_r` with `O`, updates child `parentDist`s, and
  recomputes `r(O)` via `recomputeRadius` (`main.tex:556-560`). -/
noncomputable def insert (M : PseudoMetricSubsetSpace α) : SuperMTree α → α → SuperMTree α
  | .leaf entries, O => .leaf ({ obj := O, parentDist := 0 } :: entries)
  | .internal [], _ => .internal []
  | .internal (e₀ :: es), O => by
      classical
      let idx := nearestRoutingIdx M O (e₀ :: es)
      let hlt : idx < (e₀ :: es).length := nearestRoutingIdx_lt M O (List.cons_ne_nil e₀ es)
      let e := (e₀ :: es)[idx]'hlt
      let child' := insert M e.child O
      let e' : RoutingEntry α (SuperMTree α) :=
        if M.le e.obj O then
          { obj := e.obj
            radius := max e.radius (M.dist e.obj O)
            parentDist := e.parentDist
            child := updateParentDist M e.obj child' }
        else
          { obj := O
            radius := recomputeRadius M O child'
            parentDist := 0
            child := updateParentDist M O child' }
      exact .internal ((e₀ :: es).set idx e')
termination_by t _ => sizeOf t
decreasing_by
  exact sizeOf_child_lt_internal (List.getElem_mem hlt)

/-- Every object in `(u.insert M O).objects` is either `O` or already in `u.objects`. -/
private lemma mem_objects_insert_imp {M : PseudoMetricSubsetSpace α} {u : SuperMTree α} {O y : α}
    (hy : y ∈ (u.insert M O).objects) : y = O ∨ y ∈ u.objects := by
  classical
  cases hu : u with
  | leaf les =>
    rw [hu, insert, mem_objects_leaf] at hy
    obtain ⟨le_e, hle_m, rfl⟩ := hy
    rcases List.mem_cons.mp hle_m with rfl | hrest
    · exact Or.inl rfl
    · exact Or.inr (mem_objects_leaf.mpr ⟨le_e, hrest, rfl⟩)
  | internal ies =>
    cases ies with
    | nil =>
      rw [hu, insert, mem_objects_internal] at hy
      obtain ⟨_, hmem, _⟩ := hy
      exact (List.not_mem_nil hmem).elim
    | cons r₀ rs =>
      rw [hu, insert, mem_objects_internal] at hy
      obtain ⟨r, hr, hyr⟩ := hy
      rcases mem_of_mem_set hr with hr_old | hr_new
      · exact Or.inr (mem_objects_internal.mpr ⟨r, hr_old, hyr⟩)
      · subst hr_new
        set j := nearestRoutingIdx M O (r₀ :: rs)
        have hj : j < (r₀ :: rs).length := nearestRoutingIdx_lt M O (List.cons_ne_nil r₀ rs)
        set rj := (r₀ :: rs)[j]'hj
        have hrj_mem : rj ∈ r₀ :: rs := List.getElem_mem hj
        have hyr' : y ∈ (rj.child.insert M O).objects := by
          by_cases hcond : M.le rj.obj O <;>
            simp only [hcond, ↓reduceIte, updateParentDist_objects] at hyr <;> exact hyr
        rcases mem_objects_insert_imp hyr' with rfl | hyold
        · exact Or.inl rfl
        · exact Or.inr (mem_objects_internal.mpr ⟨rj, hrj_mem, hyold⟩)
termination_by sizeOf u
decreasing_by
  subst hu
  exact sizeOf_child_lt_internal hrj_mem

/-- Combined inductive invariant for `SuperMTree.insert`: inserting any `O` into a valid
SuperM-Tree `t` (with `IsValid M none t`) preserves `IsValid M none`, preserves `IsBalanced`,
preserves `HasNonemptyInternals`, keeps every top-level object equal to either `O` or an existing
top-level object of `t`, and (when `t.HasNonemptyInternals`) adds precisely `O` to `t.objects`. -/
theorem insert_invariant {M : PseudoMetricSubsetSpace α} {t : SuperMTree α} {O : α}
    (hval : IsValid M none t) :
    IsValid M none (t.insert M O) ∧
    (∀ h, IsBalanced t h → IsBalanced (t.insert M O) h) ∧
    (HasNonemptyInternals t → HasNonemptyInternals (t.insert M O)) ∧
    (∀ c ∈ (t.insert M O).topObjects, c = O ∨ c ∈ t.topObjects) ∧
    (HasNonemptyInternals t → ∀ x, x ∈ (t.insert M O).objects ↔ x = O ∨ x ∈ t.objects) := by
  classical
  cases ht : t with
  | leaf entries =>
    rw [insert]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [isValid_leaf_iff]; intro _ _ _ hp; cases hp
    · intro h hb; simpa [isBalanced_leaf_iff] using hb
    · intro _; exact hasNonemptyInternals_leaf _
    · intro c hc
      simp only [topObjects, List.map_cons, List.mem_cons] at hc ⊢
      exact hc
    · intro _ x
      simp only [mem_objects_leaf, List.mem_cons]
      constructor
      · rintro ⟨e, rfl | he, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨e, he, rfl⟩
      · rintro (rfl | ⟨e, he, rfl⟩)
        · exact ⟨⟨x, 0⟩, Or.inl rfl, rfl⟩
        · exact ⟨e, Or.inr he, rfl⟩
  | internal entries =>
    cases entries with
    | nil =>
      rw [ht] at hval
      rw [insert]
      refine ⟨hval, fun _ hb ↦ hb, id, fun _ hc ↦ Or.inr hc, fun hne ↦ ?_⟩
      exfalso
      exact (hasNonemptyInternals_internal_iff.mp hne).1 rfl
    | cons e₀ es =>
      rw [ht] at hval
      have hval_all := isValid_internal_iff.mp hval
      set idx := nearestRoutingIdx M O (e₀ :: es)
      have hlt : idx < (e₀ :: es).length := nearestRoutingIdx_lt M O (List.cons_ne_nil e₀ es)
      set e := (e₀ :: es)[idx]'hlt
      have he_mem : e ∈ e₀ :: es := List.getElem_mem hlt
      obtain ⟨he_r, _, he_cov, he_ch⟩ := hval_all e he_mem
      have hch_none : IsValid M none e.child := isValid_none_of_isValid he_ch
      have ih := insert_invariant (t := e.child) (O := O) hch_none
      obtain ⟨ih_val, ih_bal, ih_ne, ih_top, ih_obj⟩ := ih
      set child' := e.child.insert M O
      set e' : RoutingEntry α (SuperMTree α) :=
        if M.le e.obj O then
          { obj := e.obj
            radius := max e.radius (M.dist e.obj O)
            parentDist := e.parentDist
            child := updateParentDist M e.obj child' }
        else
          { obj := O
            radius := recomputeRadius M O child'
            parentDist := 0
            child := updateParentDist M O child' }
      have hins_eq : (SuperMTree.internal (e₀ :: es)).insert M O =
          .internal ((e₀ :: es).set idx e') := by
        rw [insert]
      have he_top_ord : ∀ c ∈ e.child.topObjects, M.le e.obj c := by
        cases hch_t : e.child with
        | leaf les =>
          intro c hc
          simp only [topObjects, List.mem_map] at hc
          obtain ⟨le_e, hle_mem, rfl⟩ := hc
          rw [hch_t, isValid_leaf_iff] at he_ch
          exact (he_ch le_e hle_mem e.obj rfl).1
        | internal ies =>
          intro c hc
          simp only [topObjects, List.mem_map] at hc
          obtain ⟨ie_e, hie_mem, rfl⟩ := hc
          rw [hch_t, isValid_internal_iff] at he_ch
          exact ((he_ch ie_e hie_mem).2.1 e.obj rfl).1
      have he'_valid : 0 ≤ e'.radius ∧
          (∀ x ∈ e'.child.objects, M.le e'.obj x ∧ M.dist e'.obj x ≤ e'.radius) ∧
          IsValid M (some e'.obj) e'.child := by
        by_cases hle : M.le e.obj O
        · have he'_eq : e' =
              { obj := e.obj
                radius := max e.radius (M.dist e.obj O)
                parentDist := e.parentDist
                child := updateParentDist M e.obj child' } := by
            simp only [e', hle, ↓reduceIte]
          rw [he'_eq]
          have htop' : ∀ c ∈ child'.topObjects, M.le e.obj c := by
            intro c hc
            rcases ih_top c hc with rfl | hcold
            · exact hle
            · exact he_top_ord c hcold
          obtain ⟨hch_upd, _⟩ := recomputeRadius_covers ih_val htop'
          refine ⟨le_max_of_le_left he_r, ?_, hch_upd⟩
          intro x hx
          rw [updateParentDist_objects] at hx
          rcases mem_objects_insert_imp hx with rfl | hxold
          · exact ⟨hle, le_max_right _ _⟩
          · obtain ⟨ho, hd⟩ := he_cov x hxold
            exact ⟨ho, le_max_of_le_left hd⟩
        · have he'_eq : e' =
              { obj := O
                radius := recomputeRadius M O child'
                parentDist := 0
                child := updateParentDist M O child' } := by
            simp only [e', hle, ↓reduceIte]
          rw [he'_eq]
          have hOe : M.le O e.obj := M.preorder.le_of_not_le hle
          have htop' : ∀ c ∈ child'.topObjects, M.le O c := by
            intro c hc
            rcases ih_top c hc with rfl | hcold
            · exact M.preorder.le_refl _
            · exact M.preorder.le_trans hOe (he_top_ord c hcold)
          obtain ⟨hch_upd, hcov_upd⟩ := recomputeRadius_covers ih_val htop'
          refine ⟨recomputeRadius_nonneg M O child', ?_, hch_upd⟩
          intro x hx
          rw [updateParentDist_objects] at hx
          exact hcov_upd x hx
      rw [hins_eq]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [isValid_internal_iff]
        intro r hr
        rcases mem_of_mem_set hr with hr_old | rfl
        · exact hval_all r hr_old
        · exact ⟨he'_valid.1, (fun _ hp ↦ nomatch hp), he'_valid.2.1, he'_valid.2.2⟩
      · intro h hb
        rw [isBalanced_internal_iff] at hb ⊢
        obtain ⟨h', hh', hch_b⟩ := hb
        refine ⟨h', hh', fun r hr ↦ ?_⟩
        rcases mem_of_mem_set hr with hr_old | rfl
        · exact hch_b r hr_old
        · have hbal_ch' : IsBalanced child' h' := ih_bal h' (hch_b e he_mem)
          by_cases hle : M.le e.obj O
          · simp only [e', hle, ↓reduceIte]
            exact updateParentDist_isBalanced M e.obj hbal_ch'
          · simp only [e', hle, ↓reduceIte]
            exact updateParentDist_isBalanced M O hbal_ch'
      · intro hne
        rw [hasNonemptyInternals_internal_iff] at hne ⊢
        refine ⟨?_, fun r hr ↦ ?_⟩
        · intro hnil
          have hlen := congrArg List.length hnil
          simp at hlen
        · rcases mem_of_mem_set hr with hr_old | rfl
          · exact hne.2 r hr_old
          · have hne_ch' : HasNonemptyInternals child' := ih_ne (hne.2 e he_mem)
            by_cases hle : M.le e.obj O
            · simp only [e', hle, ↓reduceIte]
              exact updateParentDist_hasNonemptyInternals M e.obj hne_ch'
            · simp only [e', hle, ↓reduceIte]
              exact updateParentDist_hasNonemptyInternals M O hne_ch'
      · intro c hc
        simp only [topObjects, List.mem_map] at hc ⊢
        obtain ⟨r, hr, rfl⟩ := hc
        rcases mem_of_mem_set hr with hr_old | rfl
        · exact Or.inr ⟨r, hr_old, rfl⟩
        · by_cases hle : M.le e.obj O
          · simp only [e', hle, ↓reduceIte]
            exact Or.inr ⟨e, he_mem, rfl⟩
          · simp only [e', hle, ↓reduceIte]
            exact Or.inl trivial
      · intro hne x
        have hne_ch : HasNonemptyInternals e.child :=
          (hasNonemptyInternals_internal_iff.mp hne).2 e he_mem
        have he'_obj : e'.child.objects = child'.objects := by
          by_cases hle : M.le e.obj O <;> simp [e', hle]
        rw [mem_objects_internal, mem_objects_internal]
        constructor
        · rintro ⟨r, hr, hxr⟩
          rcases mem_of_mem_set hr with hr_old | rfl
          · exact Or.inr ⟨r, hr_old, hxr⟩
          · rw [he'_obj] at hxr
            rcases (ih_obj hne_ch x).mp hxr with rfl | hx_old
            · exact Or.inl rfl
            · exact Or.inr ⟨e, he_mem, hx_old⟩
        · rintro (rfl | ⟨r, hr, hxr⟩)
          · refine ⟨e', mem_set_self hlt, ?_⟩
            rw [he'_obj]
            exact (ih_obj hne_ch x).mpr (Or.inl rfl)
          · obtain ⟨k, hk, hkr⟩ := List.getElem_of_mem hr
            by_cases hki : k = idx
            · subst hki
              have hre : r = e := hkr.symm
              subst hre
              refine ⟨e', mem_set_self hlt, ?_⟩
              rw [he'_obj]
              exact (ih_obj hne_ch x).mpr (Or.inr hxr)
            · have hr_in : r ∈ (e₀ :: es).set idx e' := by
                have hk' : k < ((e₀ :: es).set idx e').length := by
                  rw [List.length_set]; exact hk
                have hget : ((e₀ :: es).set idx e')[k]'hk' = r := by
                  rw [List.getElem_set_ne (Ne.symm hki), hkr]
                rw [← hget]
                exact List.getElem_mem hk'
              exact ⟨r, hr_in, hxr⟩
termination_by sizeOf t
decreasing_by
  subst ht
  exact sizeOf_child_lt_internal he_mem

/-- Algorithm 2 (`alg:insert`, `main.tex:546-565`) preserves SuperM-Tree validity. -/
theorem insert_isValid {M : PseudoMetricSubsetSpace α} {t : SuperMTree α} {O : α}
    (hval : IsValid M none t) :
    IsValid M none (t.insert M O) :=
  (insert_invariant hval).1

/-- Algorithm 2 (`alg:insert`) preserves uniform leaf depth (`IsBalanced`). -/
theorem insert_isBalanced {M : PseudoMetricSubsetSpace α} {t : SuperMTree α} {O : α} {h : ℕ}
    (hval : IsValid M none t) (hbal : IsBalanced t h) :
    IsBalanced (t.insert M O) h :=
  (insert_invariant hval).2.1 h hbal

/-- Algorithm 2 (`alg:insert`) adds precisely `O` to the indexed objects of any valid tree with
nonempty internal nodes. -/
theorem mem_insert_objects {M : PseudoMetricSubsetSpace α} {t : SuperMTree α} {O : α}
    (hval : IsValid M none t) (hne : HasNonemptyInternals t) (x : α) :
    x ∈ (t.insert M O).objects ↔ x = O ∨ x ∈ t.objects :=
  (insert_invariant hval).2.2.2.2 hne x

/-- End-to-end query-after-insert correctness combining Algorithm 1 (`alg:ennquery`) and
Algorithm 2 (`alg:insert`). -/
theorem mem_rangeQuery_insert_iff {M : PseudoMetricSubsetSpace α} {t : SuperMTree α}
    {O Q x : α} {rQ : ℝ}
    (hval : IsValid M none t) (hne : HasNonemptyInternals t) :
    x ∈ rangeQuery M none (t.insert M O) Q rQ ↔
      (x = O ∨ x ∈ t.objects) ∧ M.le x Q ∧ M.dist x Q ≤ rQ := by
  rw [mem_rangeQuery_iff (insert_isValid hval), mem_insert_objects hval hne]

end SuperMTree

/-! ### Multi-Level Intended-Domain Non-Vacuity Witnesses -/

/-- Private helper constructing a valid, balanced height-1 SuperM-Tree with 2 routing entries and
4 leaf entries `(a₁, a₂)` and `(b₁, b₂)` whenever `a₁ ⊑ a₂` with `d(a₁, a₂) ≤ r₁` and `b₁ ⊑ b₂`
with `d(b₁, b₂) ≤ r₂`. -/
private lemma exists_two_leaf_valid_tree {α : Type*} (M : PseudoMetricSubsetSpace α)
    {a₁ a₂ b₁ b₂ : α} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (ha : M.le a₁ a₂) (hda : M.dist a₁ a₂ ≤ r₁)
    (hb : M.le b₁ b₂) (hdb : M.dist b₁ b₂ ≤ r₂) :
    ∃ t : SuperMTree α,
      SuperMTree.IsValid M none t ∧
      SuperMTree.IsBalanced t 1 ∧
      SuperMTree.HasNonemptyInternals t ∧
      t.objects = [a₁, a₂, b₁, b₂] := by
  let leaf1 : SuperMTree α :=
    .leaf [{ obj := a₁, parentDist := M.dist a₁ a₁ }, { obj := a₂, parentDist := M.dist a₁ a₂ }]
  let leaf2 : SuperMTree α :=
    .leaf [{ obj := b₁, parentDist := M.dist b₁ b₁ }, { obj := b₂, parentDist := M.dist b₁ b₂ }]
  let rt1 : RoutingEntry α (SuperMTree α) :=
    { obj := a₁, radius := r₁, parentDist := 0, child := leaf1 }
  let rt2 : RoutingEntry α (SuperMTree α) :=
    { obj := b₁, radius := r₂, parentDist := 0, child := leaf2 }
  let t : SuperMTree α := .internal [rt1, rt2]
  have hval : SuperMTree.IsValid M none t := by
    rw [SuperMTree.isValid_internal_iff]
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · refine ⟨hr₁, (fun _ hp ↦ nomatch hp), ?_, ?_⟩
      · intro x hx
        rw [SuperMTree.mem_objects_leaf] at hx
        obtain ⟨e, he, rfl⟩ := hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact ⟨M.preorder.le_refl _, by rw [M.dist_self]; exact hr₁⟩
        · exact ⟨ha, hda⟩
      · rw [SuperMTree.isValid_leaf_iff]
        intro e he p hp
        injection hp with hpEq; subst hpEq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact ⟨M.preorder.le_refl _, rfl⟩
        · exact ⟨ha, rfl⟩
    · refine ⟨hr₂, (fun _ hp ↦ nomatch hp), ?_, ?_⟩
      · intro x hx
        rw [SuperMTree.mem_objects_leaf] at hx
        obtain ⟨e, he, rfl⟩ := hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact ⟨M.preorder.le_refl _, by rw [M.dist_self]; exact hr₂⟩
        · exact ⟨hb, hdb⟩
      · rw [SuperMTree.isValid_leaf_iff]
        intro e he p hp
        injection hp with hpEq; subst hpEq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact ⟨M.preorder.le_refl _, rfl⟩
        · exact ⟨hb, rfl⟩
  have hbal : SuperMTree.IsBalanced t 1 := by
    rw [SuperMTree.isBalanced_internal_iff]
    refine ⟨0, rfl, fun r hr ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> rw [SuperMTree.isBalanced_leaf_iff]
  have hne : SuperMTree.HasNonemptyInternals t := by
    rw [SuperMTree.hasNonemptyInternals_internal_iff]
    refine ⟨List.cons_ne_nil _ _, fun r hr ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact SuperMTree.hasNonemptyInternals_leaf _
  exact ⟨t, hval, hbal, hne, by simp [t, rt1, rt2, leaf1, leaf2]⟩

/-- Multi-level (height 1, 2 routing entries, 4 indexed sequences) non-vacuity witness for a
valid, balanced SuperM-Tree over the windowed L2 subsequence space `l2PseudoMetricSubsetSpace ℝ`,
together with a verified `rangeQuery` hit. -/
theorem superMTree_l2_witness :
    ∃ t : SuperMTree (List ℝ),
      SuperMTree.IsValid (l2PseudoMetricSubsetSpace ℝ) none t ∧
      SuperMTree.IsBalanced t 1 ∧
      SuperMTree.HasNonemptyInternals t ∧
      t.objects.length = 4 ∧
      ([0, 1] : List ℝ) ∈
        SuperMTree.rangeQuery (l2PseudoMetricSubsetSpace ℝ) none t [0, 1, 2] 0 := by
  let M := l2PseudoMetricSubsetSpace ℝ
  have hd12 : M.dist [0] [0, 1] ≤ 0 := by
    rw [l2PseudoMetricSubsetSpace_dist]
    exact le_of_eq l2SubseqDist_counterexample.2.2.2.1
  have hd34 : M.dist [5] [5, 6] ≤ 0 := by
    rw [l2PseudoMetricSubsetSpace_dist]
    refine le_of_eq ?_
    rw [l2SubseqDist_eq_zero_iff (by simp)]
    exact ⟨0, by simp, subseq_cons_zero_one 5 [6]⟩
  have h12 : M.le [0] [0, 1] := (l2PseudoMetricSubsetSpace_le ℝ _ _).mpr (by simp)
  have h34 : M.le [5] [5, 6] := (l2PseudoMetricSubsetSpace_le ℝ _ _).mpr (by simp)
  obtain ⟨t, hval, hbal, hne, hobjs⟩ := exists_two_leaf_valid_tree M le_rfl le_rfl h12 hd12 h34 hd34
  refine ⟨t, hval, hbal, hne, by rw [hobjs]; rfl, ?_⟩
  rw [SuperMTree.mem_rangeQuery_iff hval, hobjs]
  refine ⟨by simp, (l2PseudoMetricSubsetSpace_le ℝ _ _).mpr (by simp), ?_⟩
  rw [l2PseudoMetricSubsetSpace_dist]
  refine le_of_eq ?_
  rw [l2SubseqDist_eq_zero_iff (by simp)]
  refine ⟨0, by simp, ?_⟩
  exact subseq_append_middle ([] : List ℝ) [0, 1] [2]

/-- Multi-level non-vacuity witness for a valid, balanced SuperM-Tree over the directed Hausdorff
space `shdPseudoMetricSubsetSpace ℝ`, together with a verified `rangeQuery` hit. -/
theorem superMTree_shd_witness :
    ∃ t : SuperMTree (Finset ℝ),
      SuperMTree.IsValid (shdPseudoMetricSubsetSpace ℝ) none t ∧
      SuperMTree.IsBalanced t 1 ∧
      SuperMTree.HasNonemptyInternals t ∧
      t.objects.length = 4 ∧
      ({0, 1} : Finset ℝ) ∈
        SuperMTree.rangeQuery (shdPseudoMetricSubsetSpace ℝ) none t {0, 1, 2} 0 := by
  let M := shdPseudoMetricSubsetSpace ℝ
  have hsub12 : ({0} : Finset ℝ) ⊆ {0, 1} := by
    intro x hx; simp only [Finset.mem_singleton, Finset.mem_insert] at hx ⊢; exact Or.inl hx
  have hsub34 : ({5} : Finset ℝ) ⊆ {5, 6} := by
    intro x hx; simp only [Finset.mem_singleton, Finset.mem_insert] at hx ⊢; exact Or.inl hx
  have hsub2q : ({0, 1} : Finset ℝ) ⊆ {0, 1, 2} := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  have hd12 : M.dist {0} {0, 1} ≤ 0 := by
    rw [shdPseudoMetricSubsetSpace_dist]
    exact le_of_eq ((shd_eq_zero_iff_subset ⟨0, by simp⟩).mpr hsub12)
  have hd34 : M.dist {5} {5, 6} ≤ 0 := by
    rw [shdPseudoMetricSubsetSpace_dist]
    exact le_of_eq ((shd_eq_zero_iff_subset ⟨5, by simp⟩).mpr hsub34)
  have hd2q : M.dist {0, 1} {0, 1, 2} ≤ 0 := by
    rw [shdPseudoMetricSubsetSpace_dist]
    exact le_of_eq ((shd_eq_zero_iff_subset ⟨0, by simp⟩).mpr hsub2q)
  have h12 : M.le {0} {0, 1} :=
    (shdPseudoMetricSubsetSpace_le ℝ _ _).mpr (Finset.card_le_card hsub12)
  have h34 : M.le {5} {5, 6} :=
    (shdPseudoMetricSubsetSpace_le ℝ _ _).mpr (Finset.card_le_card hsub34)
  obtain ⟨t, hval, hbal, hne, hobjs⟩ := exists_two_leaf_valid_tree M le_rfl le_rfl h12 hd12 h34 hd34
  refine ⟨t, hval, hbal, hne, by rw [hobjs]; rfl, ?_⟩
  rw [SuperMTree.mem_rangeQuery_iff hval, hobjs]
  exact ⟨by simp, (shdPseudoMetricSubsetSpace_le ℝ _ _).mpr (Finset.card_le_card hsub2q), hd2q⟩

/-- Multi-level non-vacuity witness for a valid, balanced SuperM-Tree over the subsequence
Dog-Keeper space `sdkPseudoMetricSubsetSpace ℝ`. -/
theorem superMTree_sdk_witness :
    ∃ t : SuperMTree (List ℝ),
      SuperMTree.IsValid (sdkPseudoMetricSubsetSpace ℝ) none t ∧
      SuperMTree.IsBalanced t 1 ∧
      SuperMTree.HasNonemptyInternals t ∧
      t.objects.length = 4 := by
  let M := sdkPseudoMetricSubsetSpace ℝ
  have hd12 : M.dist [0] [0, 1] ≤ 0 := by
    rw [sdkPseudoMetricSubsetSpace_dist]
    exact le_of_eq sdk_counterexample_diff_len.2.2.2.1
  have hd34 : M.dist [5] [5, 6] ≤ 0 := by
    rw [sdkPseudoMetricSubsetSpace_dist]
    have h0 : esdk ([5] : List ℝ) [5, 6] = 0 := by
      refine le_antisymm ?_ zero_le
      have h := esdk_le_edk_subseq ([5] : List ℝ) [5, 6] (j := 0) (ℓ := 1) (by simp)
      rw [subseq_cons_zero_one, edk_self] at h
      exact h
    exact le_of_eq (sdk_eq_zero_of_esdk_eq_zero h0)
  have h12 : M.le [0] [0, 1] := (sdkPseudoMetricSubsetSpace_le ℝ _ _).mpr (by simp)
  have h34 : M.le [5] [5, 6] := (sdkPseudoMetricSubsetSpace_le ℝ _ _).mpr (by simp)
  obtain ⟨t, hval, hbal, hne, hobjs⟩ := exists_two_leaf_valid_tree M le_rfl le_rfl h12 hd12 h34 hd34
  exact ⟨t, hval, hbal, hne, by rw [hobjs]; rfl⟩

/-- Multi-level non-vacuity witness for a valid, balanced SuperM-Tree over a genuinely asymmetric
literal `MetricSubsetSpace ℝ`. -/
theorem superMTree_literal_witness :
    ∃ (M : MetricSubsetSpace ℝ) (t : SuperMTree ℝ),
      (∃ x y, M.dist x y ≠ M.dist y x) ∧
      SuperMTree.IsValid M.toPseudoMetricSubsetSpace none t ∧
      SuperMTree.IsBalanced t 1 ∧
      SuperMTree.HasNonemptyInternals t ∧
      t.objects.length = 4 := by
  let M : MetricSubsetSpace ℝ :=
    { preorder := TotalPreorder.ofMap (fun x : ℝ ↦ x)
      dist := fun x y ↦ if x ≤ y then y - x else 2 * (x - y)
      dist_nonneg := fun x y ↦ by split_ifs with h <;> linarith
      dist_self := fun x ↦ by simp
      dist_triangle := fun {x y z} hxy hyz ↦ by
        simp only [TotalPreorder.ofMap_le] at hxy hyz
        have hxz : x ≤ z := le_trans hxy hyz
        simp only [hxy, hyz, hxz, ↓reduceIte]
        linarith
      eq_of_dist_eq_zero := fun {x y} h ↦ by split_ifs at h with hxy <;> linarith }
  have ha : M.le 0 1 := by
    change (TotalPreorder.ofMap (fun x : ℝ ↦ x)).le 0 1
    rw [TotalPreorder.ofMap_le]; norm_num
  have hb : M.le 5 6 := by
    change (TotalPreorder.ofMap (fun x : ℝ ↦ x)).le 5 6
    rw [TotalPreorder.ofMap_le]; norm_num
  have hda : M.dist 0 1 ≤ 1 := by
    change (if (0 : ℝ) ≤ 1 then (1 : ℝ) - 0 else 2 * (0 - 1)) ≤ 1; norm_num
  have hdb : M.dist 5 6 ≤ 1 := by
    change (if (5 : ℝ) ≤ 6 then (6 : ℝ) - 5 else 2 * (5 - 6)) ≤ 1; norm_num
  obtain ⟨t, hval, hbal, hne, hobjs⟩ :=
    exists_two_leaf_valid_tree M.toPseudoMetricSubsetSpace
      (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1) ha hda hb hdb
  have hasym : M.dist 0 1 ≠ M.dist 1 0 := by
    change (if (0 : ℝ) ≤ 1 then (1 : ℝ) - 0 else 2 * (0 - 1)) ≠
      (if (1 : ℝ) ≤ 0 then (0 : ℝ) - 1 else 2 * (1 - 0))
    norm_num
  exact ⟨M, t, ⟨0, 1, hasym⟩, hval, hbal, hne, by rw [hobjs]; rfl⟩

end Papers.arxiv_1901_11453

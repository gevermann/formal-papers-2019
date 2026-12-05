module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
József Balogh, Wojciech Samotij, "An efficient container lemma", arXiv:1910.09208 (v2),
https://arxiv.org/abs/1910.09208. Original paper copyright (c) 2019 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Balanced and Unbalanced `r`-Partitions of Finite Vertex Sets

This module formalizes the partition definitions and unbalanced-partition estimates of Section 6.4
(Section 6.4) of Balogh and Samotij, *An efficient container lemma*
(`arXiv:1910.09208v2`):

1. **Unordered `r`-partitions and complete `r`-partite graphs**:
   `IsRPartition`, `IsBalancedPartition`, `IsUnbalancedPartition`, `completePartiteGraph`,
   `colorable_completePartiteGraph`, `exists_rPartition_of_colorable`, and edge-counting
   identities `two_mul_completePartiteGraph_edgeFinset_card` and
   `completePartiteGraph_edgeFinset_card`.
2. **Partition and graph families**: `rPartitions`, `balancedPartitions`, `unbalancedPartitions`,
   `colorableGraphs`, `graphsCloseToUnbalanced`, `card_rPartitions_le`, `card_filter_le_graph`,
   and `card_graphs_le_completePartiteGraph`.
3. **Unbalanced partitions and close subgraphs**:
   - Fact 6.4: `fact_unbalanced_partition`.
   - `unbalancedPartitions_card_le`: upper bound on the number of unbalanced `r`-partitions.
   - Lemma 6.5: `lemma_number_graphs_close_to_unbalanced`.

The balanced-partition intersection sum and Lemma 6.6 are proved in
`Papers.arxiv_1910_09208.ColorableCount`.

## Main declarations

- `Papers.arxiv_1910_09208.IsRPartition`,
  `Papers.arxiv_1910_09208.IsBalancedPartition`,
  `Papers.arxiv_1910_09208.IsUnbalancedPartition`: unordered, balanced, and unbalanced
  `r`-partitions of `Fin n`.
- `Papers.arxiv_1910_09208.completePartiteGraph`,
  `Papers.arxiv_1910_09208.colorable_completePartiteGraph`,
  `Papers.arxiv_1910_09208.exists_rPartition_of_colorable`,
  `Papers.arxiv_1910_09208.two_mul_completePartiteGraph_edgeFinset_card`,
  `Papers.arxiv_1910_09208.completePartiteGraph_edgeFinset_card`: complete multipartite
  graphs associated to partitions, colorability, and edge counts.
- `Papers.arxiv_1910_09208.rPartitions`,
  `Papers.arxiv_1910_09208.balancedPartitions`,
  `Papers.arxiv_1910_09208.unbalancedPartitions`,
  `Papers.arxiv_1910_09208.colorableGraphs`,
  `Papers.arxiv_1910_09208.graphsCloseToUnbalanced`,
  `Papers.arxiv_1910_09208.card_rPartitions_le`,
  `Papers.arxiv_1910_09208.card_filter_le_graph`,
  `Papers.arxiv_1910_09208.card_graphs_le_completePartiteGraph`.
- `Papers.arxiv_1910_09208.fact_unbalanced_partition`: edge gap for unbalanced partitions.
- `Papers.arxiv_1910_09208.unbalancedPartitions_card_le`: upper bound on
  `(unbalancedPartitions n r).card`.
- `Papers.arxiv_1910_09208.lemma_number_graphs_close_to_unbalanced`: upper bound on the
  number of graphs close to an unbalanced `r`-partition.

## Source correspondence

Corresponds to `balogh2020.tex`
(`arXiv:1910.09208v2`), Section 6.4:
- Fact 6.4 → `Papers.arxiv_1910_09208.fact_unbalanced_partition`
- Lemma 6.5 →
  `Papers.arxiv_1910_09208.lemma_number_graphs_close_to_unbalanced`

-/

@[expose] public section

namespace Papers.arxiv_1910_09208

open Finset SimpleGraph

/-! ### 1. Unordered `r`-Partitions and Complete Partite Graphs -/

section Partitions

/-- An unordered `r`-partition of `Fin n`: a collection `π` of at most `r` pairwise disjoint
nonempty subsets of `Fin n` whose union is all of `Fin n`. -/
def IsRPartition (n r : ℕ) (π : Finset (Finset (Fin n))) : Prop :=
  π.card ≤ r ∧ (∀ P ∈ π, P.Nonempty) ∧
    (π : Set (Finset (Fin n))).PairwiseDisjoint id ∧ π.biUnion id = Finset.univ

/-- Definitional unfolding of `IsRPartition`. -/
lemma isRPartition_def (n r : ℕ) (π : Finset (Finset (Fin n))) :
    IsRPartition n r π =
      (π.card ≤ r ∧ (∀ P ∈ π, P.Nonempty) ∧
        (π : Set (Finset (Fin n))).PairwiseDisjoint id ∧ π.biUnion id = Finset.univ) :=
  rfl

/-- Characterization of `IsRPartition`. -/
@[simp, grind =]
lemma isRPartition_iff (n r : ℕ) (π : Finset (Finset (Fin n))) :
    IsRPartition n r π ↔
      π.card ≤ r ∧ (∀ P ∈ π, P.Nonempty) ∧
        (π : Set (Finset (Fin n))).PairwiseDisjoint id ∧ π.biUnion id = Finset.univ :=
  Iff.rfl

/-- A balanced `r`-partition of `Fin n`: an `r`-partition with exactly `r` parts, each of size
at least `n / (2 * r)`. -/
def IsBalancedPartition (n r : ℕ) (π : Finset (Finset (Fin n))) : Prop :=
  IsRPartition n r π ∧ π.card = r ∧ ∀ P ∈ π, (n : ℝ) / (2 * (r : ℝ)) ≤ (P.card : ℝ)

/-- Definitional unfolding of `IsBalancedPartition`. -/
lemma isBalancedPartition_def (n r : ℕ) (π : Finset (Finset (Fin n))) :
    IsBalancedPartition n r π =
      (IsRPartition n r π ∧ π.card = r ∧ ∀ P ∈ π, (n : ℝ) / (2 * (r : ℝ)) ≤ (P.card : ℝ)) :=
  rfl

/-- Characterization of `IsBalancedPartition`. -/
@[simp, grind =]
lemma isBalancedPartition_iff (n r : ℕ) (π : Finset (Finset (Fin n))) :
    IsBalancedPartition n r π ↔
      IsRPartition n r π ∧ π.card = r ∧ ∀ P ∈ π, (n : ℝ) / (2 * (r : ℝ)) ≤ (P.card : ℝ) :=
  Iff.rfl

/-- An unbalanced `r`-partition of `Fin n`: an `r`-partition that is not balanced. -/
def IsUnbalancedPartition (n r : ℕ) (π : Finset (Finset (Fin n))) : Prop :=
  IsRPartition n r π ∧ ¬ IsBalancedPartition n r π

/-- Definitional unfolding of `IsUnbalancedPartition`. -/
lemma isUnbalancedPartition_def (n r : ℕ) (π : Finset (Finset (Fin n))) :
    IsUnbalancedPartition n r π = (IsRPartition n r π ∧ ¬ IsBalancedPartition n r π) :=
  rfl

/-- Characterization of `IsUnbalancedPartition`. -/
@[simp, grind =]
lemma isUnbalancedPartition_iff (n r : ℕ) (π : Finset (Finset (Fin n))) :
    IsUnbalancedPartition n r π ↔ IsRPartition n r π ∧ ¬ IsBalancedPartition n r π :=
  Iff.rfl

/-- The complete multipartite graph `K_π` on `V` whose independent color classes are the parts
of `π`: distinct vertices are adjacent if and only if no part in `π` contains both. -/
def completePartiteGraph {V : Type*} (π : Finset (Finset V)) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∀ P ∈ π, ¬ (u ∈ P ∧ v ∈ P)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, fun P hP ⟨hv, hu⟩ ↦ h P hP ⟨hu, hv⟩⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional unfolding of `completePartiteGraph`. -/
lemma completePartiteGraph_def {V : Type*} (π : Finset (Finset V)) :
    completePartiteGraph π =
      { Adj := fun u v ↦ u ≠ v ∧ ∀ P ∈ π, ¬ (u ∈ P ∧ v ∈ P)
        symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, fun P hP ⟨hv, hu⟩ ↦ h P hP ⟨hu, hv⟩⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } :=
  rfl

/-- Decidability of adjacency in `completePartiteGraph π`. -/
instance instDecidableRelCompletePartiteGraph {V : Type*} (π : Finset (Finset V)) [DecidableEq V] :
    DecidableRel (completePartiteGraph π).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ ∀ P ∈ π, ¬ (u ∈ P ∧ v ∈ P)))

/-- Adjacency characterization for `completePartiteGraph`. -/
@[simp, grind =]
lemma completePartiteGraph_adj {V : Type*} (π : Finset (Finset V)) (u v : V) :
    (completePartiteGraph π).Adj u v ↔ u ≠ v ∧ ∀ P ∈ π, ¬ (u ∈ P ∧ v ∈ P) :=
  Iff.rfl

/-- Vertices belonging to distinct parts of a pairwise disjoint family `π` are adjacent in
`completePartiteGraph π`. -/
lemma completePartiteGraph_adj_of_mem {V : Type*} {π : Finset (Finset V)}
    (hπ : (π : Set (Finset V)).PairwiseDisjoint id) {P Q : Finset V}
    (hP : P ∈ π) (hQ : Q ∈ π) (hPQ : P ≠ Q) {u v : V} (hu : u ∈ P) (hv : v ∈ Q) :
    (completePartiteGraph π).Adj u v := by
  refine ⟨fun heq ↦ Finset.disjoint_left.mp (hπ hP hQ hPQ) hu (heq ▸ hv),
    fun R hR ⟨huR, hvR⟩ ↦ ?_⟩
  have hRP : R = P := by
    by_contra hne; exact Finset.disjoint_left.mp (hπ hR hP hne) huR hu
  have hRQ : R = Q := by
    by_contra hne; exact Finset.disjoint_left.mp (hπ hR hQ hne) hvR hv
  exact hPQ (hRP.symm.trans hRQ)

private lemma exists_part_of_biUnion_eq_univ {n : ℕ} {π : Finset (Finset (Fin n))}
    (hunion : π.biUnion id = Finset.univ) (v : Fin n) : ∃ P ∈ π, v ∈ P := by
  simpa using (hunion ▸ Finset.mem_univ v : v ∈ π.biUnion id)

private noncomputable def partOf {n : ℕ} {π : Finset (Finset (Fin n))}
    (hunion : π.biUnion id = Finset.univ) (v : Fin n) : Finset (Fin n) :=
  Classical.choose (exists_part_of_biUnion_eq_univ hunion v)

private lemma partOf_mem {n : ℕ} {π : Finset (Finset (Fin n))}
    (hunion : π.biUnion id = Finset.univ) (v : Fin n) : partOf hunion v ∈ π :=
  (Classical.choose_spec (exists_part_of_biUnion_eq_univ hunion v)).1

private lemma mem_partOf {n : ℕ} {π : Finset (Finset (Fin n))}
    (hunion : π.biUnion id = Finset.univ) (v : Fin n) : v ∈ partOf hunion v :=
  (Classical.choose_spec (exists_part_of_biUnion_eq_univ hunion v)).2

private lemma eq_partOf_of_mem {n : ℕ} {π : Finset (Finset (Fin n))}
    (hdisj : (π : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hunion : π.biUnion id = Finset.univ) {P : Finset (Fin n)} (hP : P ∈ π) {v : Fin n}
    (hv : v ∈ P) : P = partOf hunion v :=
  hdisj.eq (Finset.mem_coe.mpr hP) (Finset.mem_coe.mpr (partOf_mem hunion v)) fun hd ↦
    Finset.disjoint_left.mp hd hv (mem_partOf hunion v)

private lemma sum_card_of_partition {n : ℕ} {π : Finset (Finset (Fin n))}
    (hdisj : (π : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hunion : π.biUnion id = Finset.univ) : ∑ P ∈ π, P.card = n := by
  change ∑ P ∈ π, (id P).card = n
  rw [← Finset.card_biUnion hdisj, hunion, Finset.card_univ, Fintype.card_fin]

/-- Every `r`-partition `π` of `Fin n` yields an `r`-coloring of `completePartiteGraph π`. -/
theorem colorable_completePartiteGraph {n r : ℕ} {π : Finset (Finset (Fin n))}
    (hπ : IsRPartition n r π) : (completePartiteGraph π).Colorable r := by
  classical
  let e : π ≃ Fin π.card := π.equivFin
  let c : Fin n → Fin r := fun v ↦
    ⟨(e ⟨partOf hπ.2.2.2 v, partOf_mem hπ.2.2.2 v⟩).1,
      Nat.lt_of_lt_of_le (e ⟨partOf hπ.2.2.2 v, partOf_mem hπ.2.2.2 v⟩).2 hπ.1⟩
  refine ⟨SimpleGraph.Coloring.mk c fun {u v} huv hceq ↦ ?_⟩
  have hval : (c u).1 = (c v).1 := congrArg Fin.val hceq
  dsimp only [c] at hval
  have hpart_eq : partOf hπ.2.2.2 u = partOf hπ.2.2.2 v :=
    congrArg Subtype.val (e.injective (Fin.ext hval))
  exact huv.2 (partOf hπ.2.2.2 u) (partOf_mem hπ.2.2.2 u)
    ⟨mem_partOf hπ.2.2.2 u, hpart_eq ▸ mem_partOf hπ.2.2.2 v⟩

/-- Every `r`-colorable graph on `Fin n` is a subgraph of `completePartiteGraph π` for some
`r`-partition `π`. -/
theorem exists_rPartition_of_colorable {n r : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G.Colorable r) :
    ∃ π : Finset (Finset (Fin n)), IsRPartition n r π ∧ G ≤ completePartiteGraph π := by
  classical
  obtain ⟨c⟩ := hG
  let cls : Fin r → Finset (Fin n) := fun i ↦ Finset.univ.filter fun v ↦ c v = i
  let π : Finset (Finset (Fin n)) := Finset.univ.image (fun v : Fin n ↦ cls (c v))
  refine ⟨π, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · have hsub : π ⊆ (Finset.univ : Finset (Fin r)).image cls := fun P hP ↦ by
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hP
      exact Finset.mem_image_of_mem cls (Finset.mem_univ (c v))
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  · rintro P hP; obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hP
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩⟩
  · intro P₁ hP₁ P₂ hP₂ hne
    obtain ⟨v₁, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hP₁)
    obtain ⟨v₂, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hP₂)
    rw [Function.onFun, Finset.disjoint_left]
    intro w hw₁ hw₂
    have hcw₁ : c w = c v₁ := (Finset.mem_filter.mp hw₁).2
    have hcw₂ : c w = c v₂ := (Finset.mem_filter.mp hw₂).2
    exact hne (congrArg cls (hcw₁.symm.trans hcw₂))
  · ext v
    simp only [π, cls, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and,
      id_eq, iff_true]
    exact ⟨cls (c v), ⟨v, rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩⟩
  · intro u v huv
    refine ⟨G.ne_of_adj huv, fun P hP ⟨hu, hv⟩ ↦ ?_⟩
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hP
    have hcu : c u = c w := (Finset.mem_filter.mp hu).2
    have hcv : c v = c w := (Finset.mem_filter.mp hv).2
    exact c.valid huv (hcu.trans hcv.symm)

/-- Twice the number of edges of `completePartiteGraph π` plus `∑ P ∈ π, P.card ^ 2` equals
`n ^ 2` for any partition `π` of `Fin n`. -/
theorem two_mul_completePartiteGraph_edgeFinset_card {n : ℕ}
    {π : Finset (Finset (Fin n))} (hdisj : (π : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hunion : π.biUnion id = Finset.univ) :
    2 * (completePartiteGraph π).edgeFinset.card + ∑ P ∈ π, P.card ^ 2 = n ^ 2 := by
  classical
  have hnb : ∀ u : Fin n,
      (completePartiteGraph π).neighborFinset u = Finset.univ \ partOf hunion u := fun u ↦ by
    ext v
    rw [SimpleGraph.mem_neighborFinset, completePartiteGraph_adj, Finset.mem_sdiff]
    refine ⟨fun ⟨_, h⟩ ↦ ⟨Finset.mem_univ v, fun hv ↦ h _ (partOf_mem hunion u)
      ⟨mem_partOf hunion u, hv⟩⟩, fun ⟨_, hv⟩ ↦ ⟨fun huv ↦ hv (huv ▸ mem_partOf hunion u),
        fun P hP ⟨huP, hvP⟩ ↦ hv (eq_partOf_of_mem hdisj hunion hP huP ▸ hvP)⟩⟩
  have hdeg : ∀ u : Fin n,
      (completePartiteGraph π).degree u + (partOf hunion u).card = n := fun u ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb u,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have hle : (partOf hunion u).card ≤ n := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (partOf hunion u)
    omega
  have hsum_part : ∑ u : Fin n, (partOf hunion u).card = ∑ P ∈ π, P.card ^ 2 := by
    conv_lhs => rw [← hunion]
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun P hP ↦ ?_
    dsimp only [id_eq]
    have hconst : ∀ u ∈ P, (partOf hunion u).card = P.card := fun u hu ↦ by
      rw [← eq_partOf_of_mem hdisj hunion hP hu]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, sq]
  have hsum_all := Finset.sum_congr rfl fun u (_ : u ∈ Finset.univ) ↦ hdeg u
  rw [Finset.sum_add_distrib, (completePartiteGraph π).sum_degrees_eq_twice_card_edges, hsum_part,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← sq] at hsum_all
  exact hsum_all

/-- Additive edge-counting identity for `completePartiteGraph π`:
`e(K_π) + ∑ P ∈ π, (P.card).choose 2 = n.choose 2`. -/
theorem completePartiteGraph_edgeFinset_card_add {n : ℕ}
    {π : Finset (Finset (Fin n))} (hdisj : (π : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hunion : π.biUnion id = Finset.univ) :
    (completePartiteGraph π).edgeFinset.card + ∑ P ∈ π, P.card.choose 2 = n.choose 2 := by
  have hchoose : ∀ m : ℕ, 2 * m.choose 2 + m = m ^ 2 := fun m ↦ by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd]
    cases m with
    | zero => simp
    | succ k => simp; ring
  have hsum_ch : 2 * (∑ P ∈ π, P.card.choose 2) + ∑ P ∈ π, P.card = ∑ P ∈ π, P.card ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun P _ ↦ hchoose P.card
  have hsum_n := sum_card_of_partition hdisj hunion
  have h2 := two_mul_completePartiteGraph_edgeFinset_card hdisj hunion
  have hn_ch := hchoose n
  omega

/-- Exact edge count of `completePartiteGraph π`:
`e(K_π) = n.choose 2 - ∑ P ∈ π, (P.card).choose 2`. -/
theorem completePartiteGraph_edgeFinset_card {n : ℕ}
    {π : Finset (Finset (Fin n))} (hdisj : (π : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hunion : π.biUnion id = Finset.univ) :
    (completePartiteGraph π).edgeFinset.card = n.choose 2 - ∑ P ∈ π, P.card.choose 2 := by
  have hadd := completePartiteGraph_edgeFinset_card_add hdisj hunion
  omega

end Partitions

/-! ### 2. Finsets of Partitions and Colorable Graphs -/

section Families

/-- The finite set of all unordered `r`-partitions of `Fin n`. -/
noncomputable def rPartitions (n r : ℕ) : Finset (Finset (Finset (Fin n))) := by
  classical
  exact Finset.univ.filter (IsRPartition n r)

/-- Definitional unfolding of `rPartitions`. -/
lemma rPartitions_def (n r : ℕ) :
    rPartitions n r =
      @Finset.filter (Finset (Finset (Fin n))) (IsRPartition n r)
        (Classical.decPred _) Finset.univ :=
  rfl

/-- Membership characterization for `rPartitions`. -/
@[simp, grind =]
lemma mem_rPartitions_iff (n r : ℕ) (π : Finset (Finset (Fin n))) :
    π ∈ rPartitions n r ↔ IsRPartition n r π := by
  classical
  simp [rPartitions]

/-- The finite set of all balanced `r`-partitions of `Fin n`. -/
noncomputable def balancedPartitions (n r : ℕ) : Finset (Finset (Finset (Fin n))) := by
  classical
  exact Finset.univ.filter (IsBalancedPartition n r)

/-- Definitional unfolding of `balancedPartitions`. -/
lemma balancedPartitions_def (n r : ℕ) :
    balancedPartitions n r =
      @Finset.filter (Finset (Finset (Fin n))) (IsBalancedPartition n r)
        (Classical.decPred _) Finset.univ :=
  rfl

/-- Membership characterization for `balancedPartitions`. -/
@[simp, grind =]
lemma mem_balancedPartitions_iff (n r : ℕ) (π : Finset (Finset (Fin n))) :
    π ∈ balancedPartitions n r ↔ IsBalancedPartition n r π := by
  classical
  simp [balancedPartitions]

/-- The finite set of all unbalanced `r`-partitions of `Fin n`. -/
noncomputable def unbalancedPartitions (n r : ℕ) : Finset (Finset (Finset (Fin n))) := by
  classical
  exact Finset.univ.filter (IsUnbalancedPartition n r)

/-- Definitional unfolding of `unbalancedPartitions`. -/
lemma unbalancedPartitions_def (n r : ℕ) :
    unbalancedPartitions n r =
      @Finset.filter (Finset (Finset (Fin n))) (IsUnbalancedPartition n r)
        (Classical.decPred _) Finset.univ :=
  rfl

/-- Membership characterization for `unbalancedPartitions`. -/
@[simp, grind =]
lemma mem_unbalancedPartitions_iff (n r : ℕ) (π : Finset (Finset (Fin n))) :
    π ∈ unbalancedPartitions n r ↔ IsUnbalancedPartition n r π := by
  classical
  simp [unbalancedPartitions]

/-- The finite set of all `r`-colorable simple graphs on `Fin n`. -/
noncomputable def colorableGraphs (n r : ℕ) : Finset (SimpleGraph (Fin n)) := by
  classical
  exact Finset.univ.filter fun G : SimpleGraph (Fin n) ↦ G.Colorable r

/-- Definitional unfolding of `colorableGraphs`. -/
lemma colorableGraphs_def (n r : ℕ) :
    colorableGraphs n r =
      @Finset.filter (SimpleGraph (Fin n)) (fun G ↦ G.Colorable r)
        (Classical.decPred _) Finset.univ :=
  rfl

/-- Membership characterization for `colorableGraphs`. -/
@[simp, grind =]
lemma mem_colorableGraphs_iff (n r : ℕ) (G : SimpleGraph (Fin n)) :
    G ∈ colorableGraphs n r ↔ G.Colorable r := by
  classical
  simp [colorableGraphs]

/-- The finite set of simple graphs `G` on `Fin n` satisfying
`e(G \ K_π) ≤ n ^ 2 / (r * log n) ^ 2` for some unbalanced `r`-partition `π`. -/
noncomputable def graphsCloseToUnbalanced (n r : ℕ) : Finset (SimpleGraph (Fin n)) := by
  classical
  exact Finset.univ.filter fun G : SimpleGraph (Fin n) ↦
    ∃ π ∈ unbalancedPartitions n r,
      ((G \ completePartiteGraph π).edgeFinset.card : ℝ) ≤
        (n : ℝ) ^ 2 / ((r : ℝ) * Real.log n) ^ 2

/-- Definitional unfolding of `graphsCloseToUnbalanced`. -/
lemma graphsCloseToUnbalanced_def (n r : ℕ) :
    graphsCloseToUnbalanced n r = by
      classical
      exact Finset.univ.filter fun G : SimpleGraph (Fin n) ↦
        ∃ π ∈ unbalancedPartitions n r,
          ((G \ completePartiteGraph π).edgeFinset.card : ℝ) ≤
            (n : ℝ) ^ 2 / ((r : ℝ) * Real.log n) ^ 2 :=
  rfl

/-- Membership characterization for `graphsCloseToUnbalanced`. -/
@[simp, grind =]
lemma mem_graphsCloseToUnbalanced_iff (n r : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    G ∈ graphsCloseToUnbalanced n r ↔
      ∃ π ∈ unbalancedPartitions n r,
        ((G \ completePartiteGraph π).edgeFinset.card : ℝ) ≤
          (n : ℝ) ^ 2 / ((r : ℝ) * Real.log n) ^ 2 := by
  classical
  dsimp only [graphsCloseToUnbalanced]
  rw [Finset.mem_filter, and_iff_right (Finset.mem_univ G)]
  refine exists_congr fun π ↦ and_congr_right fun _ ↦ ?_
  have hcard : ∀ (i₁ i₂ : Fintype (G \ completePartiteGraph π).edgeSet),
      (@SimpleGraph.edgeFinset (Fin n) (G \ completePartiteGraph π) i₁).card =
        (@SimpleGraph.edgeFinset (Fin n) (G \ completePartiteGraph π) i₂).card := by
    intro i₁ i₂
    simp only [SimpleGraph.edgeFinset_card]
    exact congrArg (@Fintype.card _) (Subsingleton.elim i₁ i₂)
  rw [hcard _ _]

/-- Balanced `r`-partitions form a subset of all `r`-partitions. -/
lemma balancedPartitions_subset_rPartitions (n r : ℕ) :
    balancedPartitions n r ⊆ rPartitions n r := fun π hπ ↦
  (mem_rPartitions_iff n r π).mpr ((mem_balancedPartitions_iff n r π).mp hπ).1

/-- Unbalanced `r`-partitions form a subset of all `r`-partitions. -/
lemma unbalancedPartitions_subset_rPartitions (n r : ℕ) :
    unbalancedPartitions n r ⊆ rPartitions n r := fun π hπ ↦
  (mem_rPartitions_iff n r π).mpr ((mem_unbalancedPartitions_iff n r π).mp hπ).1

/-- Balanced and unbalanced `r`-partitions are disjoint. -/
lemma disjoint_balancedPartitions_unbalancedPartitions (n r : ℕ) :
    Disjoint (balancedPartitions n r) (unbalancedPartitions n r) := by
  rw [Finset.disjoint_left]
  intro π hb hu
  exact ((mem_unbalancedPartitions_iff n r π).mp hu).2 ((mem_balancedPartitions_iff n r π).mp hb)

/-- Balanced and unbalanced `r`-partitions partition `rPartitions n r`. -/
lemma balancedPartitions_union_unbalancedPartitions (n r : ℕ) :
    balancedPartitions n r ∪ unbalancedPartitions n r = rPartitions n r := by
  ext π
  simp only [Finset.mem_union, mem_balancedPartitions_iff, mem_unbalancedPartitions_iff,
    mem_rPartitions_iff, isUnbalancedPartition_iff, isBalancedPartition_iff]
  tauto

/-- Removing balanced partitions from `rPartitions n r` leaves `unbalancedPartitions n r`. -/
lemma rPartitions_sdiff_balancedPartitions (n r : ℕ) :
    rPartitions n r \ balancedPartitions n r = unbalancedPartitions n r := by
  ext π
  simp only [Finset.mem_sdiff, mem_rPartitions_iff, mem_balancedPartitions_iff,
    mem_unbalancedPartitions_iff, isUnbalancedPartition_iff]

/-- The number of unordered `r`-partitions of `Fin n` is at most `r ^ n`. -/
theorem card_rPartitions_le (n r : ℕ) : (rPartitions n r).card ≤ r ^ n := by
  classical
  let f : (Fin n → Fin r) → Finset (Finset (Fin n)) := fun c ↦
    Finset.univ.image fun v : Fin n ↦ Finset.univ.filter fun w : Fin n ↦ c w = c v
  have hsub : rPartitions n r ⊆ Finset.univ.image f := by
    intro π hπ
    rw [mem_rPartitions_iff] at hπ
    let e : π ≃ Fin π.card := π.equivFin
    let emb : π ↪ Fin r := e.toEmbedding.trans (Fin.castLEEmb hπ.1)
    let c : Fin n → Fin r := fun v ↦ emb ⟨partOf hπ.2.2.2 v, partOf_mem hπ.2.2.2 v⟩
    refine Finset.mem_image.mpr ⟨c, Finset.mem_univ c, ?_⟩
    ext P
    simp only [f, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, rfl⟩
      have hfib : (Finset.univ.filter fun w : Fin n ↦ c w = c v) = partOf hπ.2.2.2 v := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, c]
        refine ⟨fun hcw ↦ ?_, fun hw ↦ congrArg emb (Subtype.ext
          (eq_partOf_of_mem hπ.2.2.1 hπ.2.2.2 (partOf_mem hπ.2.2.2 v) hw).symm)⟩
        have heq := congrArg Subtype.val (emb.injective hcw)
        dsimp only at heq; rw [← heq]; exact mem_partOf hπ.2.2.2 w
      rw [hfib]; exact partOf_mem hπ.2.2.2 v
    · intro hP
      obtain ⟨v, hv⟩ := hπ.2.1 P hP
      refine ⟨v, ?_⟩
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, c]
      have hPv := eq_partOf_of_mem hπ.2.2.1 hπ.2.2.2 hP hv
      refine ⟨fun hcw ↦ ?_, fun hw ↦ congrArg emb (Subtype.ext
        ((eq_partOf_of_mem hπ.2.2.1 hπ.2.2.2 hP hw).symm.trans hPv))⟩
      have heq := congrArg Subtype.val (emb.injective hcw)
      dsimp only at heq; rw [hPv, ← heq]; exact mem_partOf hπ.2.2.2 w
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

/-- The number of spanning subgraphs `G ≤ H` of a finite simple graph `H` equals `2 ^ e(H)`. -/
theorem card_filter_le_graph {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [Fintype H.edgeSet] [DecidablePred fun G : SimpleGraph V ↦ G ≤ H] :
    (Finset.univ.filter fun G : SimpleGraph V ↦ G ≤ H).card = 2 ^ H.edgeFinset.card := by
  classical
  let f : Finset (Sym2 V) → SimpleGraph V := fun S ↦ SimpleGraph.fromEdgeSet (S : Set (Sym2 V))
  have hbij : H.edgeFinset.powerset.card =
      (Finset.univ.filter fun G : SimpleGraph V ↦ G ≤ H).card := by
    refine Finset.card_bij (fun S _ ↦ f S) ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_powerset] at hS
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun u v huv ↦ ?_⟩
      rw [SimpleGraph.fromEdgeSet_adj] at huv
      exact SimpleGraph.mem_edgeFinset.mp (hS huv.1)
    · intro S₁ hS₁ S₂ hS₂ heq
      simp only [Finset.mem_powerset] at hS₁ hS₂
      ext e; induction e using Sym2.ind with | _ u v =>
      have hne₁ : s(u, v) ∈ S₁ → u ≠ v := fun h ↦ H.not_isDiag_of_mem_edgeFinset (hS₁ h)
      have hne₂ : s(u, v) ∈ S₂ → u ≠ v := fun h ↦ H.not_isDiag_of_mem_edgeFinset (hS₂ h)
      have hadj : (f S₁).Adj u v ↔ (f S₂).Adj u v := by rw [heq]
      simp only [f, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe] at hadj
      exact ⟨fun h ↦ (hadj.mp ⟨h, hne₁ h⟩).1, fun h ↦ (hadj.mpr ⟨h, hne₂ h⟩).1⟩
    · intro G hG
      refine ⟨G.edgeFinset, Finset.mem_powerset.mpr fun e he ↦ ?_, ?_⟩
      · rw [SimpleGraph.mem_edgeFinset] at he ⊢
        exact SimpleGraph.edgeSet_mono (Finset.mem_filter.mp hG).2 he
      · dsimp only [f]; rw [SimpleGraph.coe_edgeFinset, SimpleGraph.fromEdgeSet_edgeSet]
  rw [← hbij, Finset.card_powerset]

/-- The number of simple graphs `G ≤ completePartiteGraph π` equals
`2 ^ (completePartiteGraph π).edgeFinset.card`. -/
theorem card_graphs_le_completePartiteGraph {n : ℕ} (π : Finset (Finset (Fin n)))
    [DecidablePred fun G : SimpleGraph (Fin n) ↦ G ≤ completePartiteGraph π] :
    (Finset.univ.filter fun G : SimpleGraph (Fin n) ↦ G ≤ completePartiteGraph π).card =
      2 ^ (completePartiteGraph π).edgeFinset.card :=
  card_filter_le_graph (completePartiteGraph π)

end Families

/-! ### 3. Unbalanced Partitions and Close Subgraphs -/

section Unbalanced

private lemma turanGraph_edgeFinset_card_of_rPartition {n r : ℕ} {π : Finset (Finset (Fin n))}
    (hπ : IsRPartition n r π) :
    (completePartiteGraph π).edgeFinset.card ≤ (SimpleGraph.turanGraph n r).edgeFinset.card := by
  have hcf : (completePartiteGraph π).CliqueFree (r + 1) :=
    (colorable_completePartiteGraph hπ).cliqueFree (Nat.lt_succ_self r)
  simpa only [Fintype.card_fin] using hcf.card_edgeFinset_le

private lemma exists_rPartition_move_of_lt {n r : ℕ} {π : Finset (Finset (Fin n))}
    (hR : IsRPartition n r π) {P Q : Finset (Fin n)} (hP : P ∈ π) (hQ : Q ∈ π) (hPQ : P ≠ Q)
    (hQP : P.card < Q.card) :
    let m := (Q.card - P.card) / 2
    ∃ π' : Finset (Finset (Fin n)), IsRPartition n r π' ∧
      (completePartiteGraph π).edgeFinset.card ≤ (completePartiteGraph π').edgeFinset.card ∧
      m ^ 2 ≤ (completePartiteGraph π').edgeFinset.card -
        (completePartiteGraph π).edgeFinset.card := by
  intro m
  have hm_le_Q : m ≤ Q.card := by omega
  obtain ⟨M, hMQ, hM_card⟩ := Finset.exists_subset_card_eq hm_le_Q
  let rest := (π.erase P).erase Q
  let P' := P ∪ M
  let Q' := Q \ M
  let π' := insert P' (insert Q' rest)
  have hPQ_disj : Disjoint P Q := hR.2.2.1 hP hQ hPQ
  have hP'_disj_Q' : Disjoint P' Q' := Finset.disjoint_left.mpr fun x hxP' hxQ' ↦ by
    rw [Finset.mem_sdiff] at hxQ'
    rcases Finset.mem_union.mp hxP' with hxP | hxM
    · exact Finset.disjoint_left.mp hPQ_disj hxP hxQ'.1
    · exact hxQ'.2 hxM
  have hP'_ne : P'.Nonempty := (hR.2.1 P hP).mono Finset.subset_union_left
  have hQ'_ne : Q'.Nonempty := Finset.card_pos.mp (by
    have := (hR.2.1 Q hQ).card_pos; rw [Finset.card_sdiff_of_subset hMQ, hM_card]; omega)
  have hP'_disj_rest : ∀ R ∈ rest, Disjoint P' R := fun R hR_mem ↦
    Finset.disjoint_union_left.mpr
      ⟨hR.2.2.1 hP (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hR_mem))
          (Finset.mem_erase.mp (Finset.mem_of_mem_erase hR_mem)).1.symm,
        Disjoint.mono_left hMQ (hR.2.2.1 hQ
          (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hR_mem))
          (Finset.mem_erase.mp hR_mem).1.symm)⟩
  have hQ'_disj_rest : ∀ R ∈ rest, Disjoint Q' R := fun R hR_mem ↦
    Disjoint.mono_left Finset.sdiff_subset (hR.2.2.1 hQ
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hR_mem))
      (Finset.mem_erase.mp hR_mem).1.symm)
  have hQ'_not_rest : Q' ∉ rest := fun h ↦
    hQ'_ne.ne_empty (disjoint_self.mp (hQ'_disj_rest Q' h))
  have hP'_not_ins : P' ∉ insert Q' rest := fun h ↦ by
    rcases Finset.mem_insert.mp h with heq | hmem
    · exact hP'_ne.ne_empty (disjoint_self.mp (heq ▸ hP'_disj_Q'))
    · exact hP'_ne.ne_empty (disjoint_self.mp (hP'_disj_rest P' hmem))
  have hdisj' : (π' : Set (Finset (Fin n))).PairwiseDisjoint id := by
    intro A hA B hB hne
    simp only [Finset.mem_coe, π', Finset.mem_insert] at hA hB
    rcases hA with rfl | rfl | hAR <;> rcases hB with rfl | rfl | hBR
    · exact absurd rfl hne
    · exact hP'_disj_Q'
    · exact hP'_disj_rest B hBR
    · exact hP'_disj_Q'.symm
    · exact absurd rfl hne
    · exact hQ'_disj_rest B hBR
    · exact (hP'_disj_rest A hAR).symm
    · exact (hQ'_disj_rest A hAR).symm
    · exact hR.2.2.1 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hAR))
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hBR)) hne
  have hunion' : π'.biUnion id = Finset.univ := by
    rw [← hR.2.2.2]; ext x
    simp only [π', P', Q', Finset.mem_biUnion, Finset.mem_insert, id_eq, exists_eq_or_imp,
      Finset.mem_union, Finset.mem_sdiff, rest, Finset.mem_erase]
    refine ⟨?_, ?_⟩
    · rintro ((hxP | hxM) | ⟨hxQ, _⟩ | ⟨R, ⟨_, _, hRmem⟩, hxR⟩)
      · exact ⟨P, hP, hxP⟩
      · exact ⟨Q, hQ, hMQ hxM⟩
      · exact ⟨Q, hQ, hxQ⟩
      · exact ⟨R, hRmem, hxR⟩
    · rintro ⟨R, hRmem, hxR⟩
      by_cases hRP : R = P
      · exact Or.inl (Or.inl (hRP ▸ hxR))
      · by_cases hRQ : R = Q
        · by_cases hxM : x ∈ M
          · exact Or.inl (Or.inr hxM)
          · exact Or.inr (Or.inl ⟨hRQ ▸ hxR, hxM⟩)
        · exact Or.inr (Or.inr ⟨R, ⟨hRQ, hRP, hRmem⟩, hxR⟩)
  have hcard' : π'.card = π.card := by
    have h2 : 2 ≤ π.card := by have := Finset.one_lt_card.mpr ⟨P, hP, Q, hQ, hPQ⟩; omega
    rw [Finset.card_insert_of_notMem hP'_not_ins, Finset.card_insert_of_notMem hQ'_not_rest,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hPQ.symm, hQ⟩), Finset.card_erase_of_mem hP]
    omega
  have hπ'_part : IsRPartition n r π' := by
    refine ⟨hcard' ▸ hR.1, ?_, hdisj', hunion'⟩
    intro R hR'
    simp only [π', Finset.mem_insert] at hR'
    rcases hR' with rfl | rfl | hR_rest
    · exact hP'_ne
    · exact hQ'_ne
    · exact hR.2.1 R (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hR_rest))
  have h2e_π := two_mul_completePartiteGraph_edgeFinset_card hR.2.2.1 hR.2.2.2
  have h2e_π' := two_mul_completePartiteGraph_edgeFinset_card hdisj' hunion'
  have hsum_π : ∑ R ∈ π, R.card ^ 2 = P.card ^ 2 + Q.card ^ 2 + ∑ R ∈ rest, R.card ^ 2 := by
    rw [← Finset.insert_erase hP, Finset.sum_insert (Finset.notMem_erase P π),
      ← Finset.insert_erase (Finset.mem_erase.mpr ⟨hPQ.symm, hQ⟩),
      Finset.sum_insert (Finset.notMem_erase Q (π.erase P))]
    ring
  have hsum_π' : ∑ R ∈ π', R.card ^ 2 = P'.card ^ 2 + Q'.card ^ 2 + ∑ R ∈ rest, R.card ^ 2 := by
    rw [Finset.sum_insert hP'_not_ins, Finset.sum_insert hQ'_not_rest]; ring
  have hP'_card : P'.card = P.card + m := by
    rw [Finset.card_union_of_disjoint (Disjoint.mono_right hMQ hPQ_disj), hM_card]
  have hQ'_card : Q'.card = Q.card - m := by rw [Finset.card_sdiff_of_subset hMQ, hM_card]
  have hm_2 : 2 * m ≤ Q.card - P.card := Nat.mul_div_le _ 2
  zify [hm_le_Q, hQP.le] at h2e_π h2e_π' hsum_π hsum_π' hP'_card hQ'_card hm_2
  rw [hP'_card, hQ'_card] at hsum_π'
  have hid : 2 * ((completePartiteGraph π').edgeFinset.card : ℤ) -
      2 * ((completePartiteGraph π).edgeFinset.card : ℤ) =
      2 * (((Q.card : ℤ) - (P.card : ℤ)) * (m : ℤ) - (m : ℤ) ^ 2) := by linarith
  have hm_sq : 2 * (m : ℤ) ^ 2 ≤
      2 * (((Q.card : ℤ) - (P.card : ℤ)) * (m : ℤ) - (m : ℤ) ^ 2) := by nlinarith
  have hle_z : ((completePartiteGraph π).edgeFinset.card : ℤ) ≤
      ((completePartiteGraph π').edgeFinset.card : ℤ) := by nlinarith
  have hle_n : (completePartiteGraph π).edgeFinset.card ≤
      (completePartiteGraph π').edgeFinset.card := Int.ofNat_le.mp hle_z
  have hgap_z : ((m ^ 2 : ℕ) : ℤ) ≤
      (((completePartiteGraph π').edgeFinset.card -
        (completePartiteGraph π).edgeFinset.card : ℕ) : ℤ) := by
    rw [Int.ofNat_sub hle_n]; push_cast; linarith
  exact ⟨π', hπ'_part, hle_n, Int.ofNat_le.mp hgap_z⟩

private lemma exists_rPartition_split_of_card_lt {n r : ℕ} {π : Finset (Finset (Fin n))}
    (hR : IsRPartition n r π) (hcard_lt : π.card + 1 ≤ r) {Q : Finset (Fin n)} (hQ : Q ∈ π)
    (hQ4 : 4 ≤ Q.card) :
    let m := Q.card / 2
    ∃ π' : Finset (Finset (Fin n)), IsRPartition n r π' ∧
      (completePartiteGraph π).edgeFinset.card ≤ (completePartiteGraph π').edgeFinset.card ∧
      m ^ 2 ≤ (completePartiteGraph π').edgeFinset.card -
        (completePartiteGraph π).edgeFinset.card := by
  intro m
  have hm_le_Q : m ≤ Q.card := by omega
  obtain ⟨M, hMQ, hM_card⟩ := Finset.exists_subset_card_eq hm_le_Q
  let Q' := Q \ M
  let rest := π.erase Q
  let π' := insert M (insert Q' rest)
  have hM_ne : M.Nonempty := Finset.card_pos.mp (by omega)
  have hQ'_ne : Q'.Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_sdiff_of_subset hMQ, hM_card]; omega)
  have hM_disj_rest : ∀ R ∈ rest, Disjoint M R := fun R hR_mem ↦
    Disjoint.mono_left hMQ (hR.2.2.1 hQ (Finset.mem_of_mem_erase hR_mem)
      (Finset.mem_erase.mp hR_mem).1.symm)
  have hQ'_disj_rest : ∀ R ∈ rest, Disjoint Q' R := fun R hR_mem ↦
    Disjoint.mono_left Finset.sdiff_subset (hR.2.2.1 hQ (Finset.mem_of_mem_erase hR_mem)
      (Finset.mem_erase.mp hR_mem).1.symm)
  have hQ'_not_rest : Q' ∉ rest := fun h ↦
    hQ'_ne.ne_empty (disjoint_self.mp (hQ'_disj_rest Q' h))
  have hM_not_ins : M ∉ insert Q' rest := fun h ↦ by
    rcases Finset.mem_insert.mp h with heq | hmem
    · have hd : Disjoint M Q' := disjoint_sdiff_self_right
      rw [heq] at hd
      exact hQ'_ne.ne_empty (disjoint_self.mp hd)
    · exact hM_ne.ne_empty (disjoint_self.mp (hM_disj_rest M hmem))
  have hdisj' : (π' : Set (Finset (Fin n))).PairwiseDisjoint id := by
    intro A hA B hB hne
    simp only [Finset.mem_coe, π', Finset.mem_insert] at hA hB
    rcases hA with rfl | rfl | hAR <;> rcases hB with rfl | rfl | hBR
    · exact absurd rfl hne
    · exact disjoint_sdiff_self_right
    · exact hM_disj_rest B hBR
    · exact disjoint_sdiff_self_right.symm
    · exact absurd rfl hne
    · exact hQ'_disj_rest B hBR
    · exact (hM_disj_rest A hAR).symm
    · exact (hQ'_disj_rest A hAR).symm
    · exact hR.2.2.1 (Finset.mem_of_mem_erase hAR) (Finset.mem_of_mem_erase hBR) hne
  have hunion' : π'.biUnion id = Finset.univ := by
    rw [← hR.2.2.2]; ext x
    simp only [π', Q', Finset.mem_biUnion, Finset.mem_insert, id_eq, exists_eq_or_imp,
      Finset.mem_sdiff, rest, Finset.mem_erase]
    refine ⟨?_, ?_⟩
    · rintro (hxM | ⟨hxQ, _⟩ | ⟨R, ⟨_, hRmem⟩, hxR⟩)
      · exact ⟨Q, hQ, hMQ hxM⟩
      · exact ⟨Q, hQ, hxQ⟩
      · exact ⟨R, hRmem, hxR⟩
    · rintro ⟨R, hRmem, hxR⟩
      by_cases hRQ : R = Q
      · by_cases hxM : x ∈ M
        · exact Or.inl hxM
        · exact Or.inr (Or.inl ⟨hRQ ▸ hxR, hxM⟩)
      · exact Or.inr (Or.inr ⟨R, ⟨hRQ, hRmem⟩, hxR⟩)
  have hcard' : π'.card ≤ r := by
    have hpos : 1 ≤ π.card := Finset.card_pos.mpr ⟨Q, hQ⟩
    rw [Finset.card_insert_of_notMem hM_not_ins, Finset.card_insert_of_notMem hQ'_not_rest,
      Finset.card_erase_of_mem hQ]
    omega
  have hπ'_part : IsRPartition n r π' := by
    refine ⟨hcard', ?_, hdisj', hunion'⟩
    intro R hR'
    simp only [π', Finset.mem_insert] at hR'
    rcases hR' with rfl | rfl | hR_rest
    · exact hM_ne
    · exact hQ'_ne
    · exact hR.2.1 R (Finset.mem_of_mem_erase hR_rest)
  have h2e_π := two_mul_completePartiteGraph_edgeFinset_card hR.2.2.1 hR.2.2.2
  have h2e_π' := two_mul_completePartiteGraph_edgeFinset_card hdisj' hunion'
  have hsum_π : ∑ R ∈ π, R.card ^ 2 = Q.card ^ 2 + ∑ R ∈ rest, R.card ^ 2 := by
    rw [← Finset.insert_erase hQ, Finset.sum_insert (Finset.notMem_erase Q π)]
  have hsum_π' : ∑ R ∈ π', R.card ^ 2 = M.card ^ 2 + Q'.card ^ 2 + ∑ R ∈ rest, R.card ^ 2 := by
    rw [Finset.sum_insert hM_not_ins, Finset.sum_insert hQ'_not_rest]; ring
  have hQ'_card : Q'.card = Q.card - m := by rw [Finset.card_sdiff_of_subset hMQ, hM_card]
  have hm2 : 2 * m ≤ Q.card := Nat.mul_div_le _ 2
  zify [hm_le_Q] at h2e_π h2e_π' hsum_π hsum_π' hQ'_card hM_card hm2
  rw [hM_card, hQ'_card] at hsum_π'
  have hid : 2 * ((completePartiteGraph π').edgeFinset.card : ℤ) -
      2 * ((completePartiteGraph π).edgeFinset.card : ℤ) =
      2 * ((m : ℤ) * ((Q.card : ℤ) - (m : ℤ))) := by linarith
  have hm_sq : 2 * (m : ℤ) ^ 2 ≤ 2 * ((m : ℤ) * ((Q.card : ℤ) - (m : ℤ))) := by nlinarith
  have hle_z : ((completePartiteGraph π).edgeFinset.card : ℤ) ≤
      ((completePartiteGraph π').edgeFinset.card : ℤ) := by nlinarith
  have hle_n : (completePartiteGraph π).edgeFinset.card ≤
      (completePartiteGraph π').edgeFinset.card := Int.ofNat_le.mp hle_z
  have hgap_z : ((m ^ 2 : ℕ) : ℤ) ≤
      (((completePartiteGraph π').edgeFinset.card -
        (completePartiteGraph π).edgeFinset.card : ℕ) : ℤ) := by
    rw [Int.ofNat_sub hle_n]; push_cast; linarith
  exact ⟨π', hπ'_part, hle_n, Int.ofNat_le.mp hgap_z⟩

/-- For `r ≥ 2` and any unbalanced `r`-partition `π` of `Fin n`,
`e(K_π) ≤ ex(n, K_{r+1}) - n ^ 2 / (16 * r ^ 2) + n`. -/
theorem fact_unbalanced_partition {n r : ℕ} (hr : 2 ≤ r)
    {π : Finset (Finset (Fin n))} (hπ : π ∈ unbalancedPartitions n r) :
    ((completePartiteGraph π).edgeFinset.card : ℝ) ≤
      (SimpleGraph.turanNumber n r : ℝ) -
        (n : ℝ) ^ 2 / (16 * (r : ℝ) ^ 2) + (n : ℝ) := by
  rw [mem_unbalancedPartitions_iff] at hπ
  obtain ⟨hR, hnot_bal⟩ := hπ
  have hr_pos : 0 < r := by omega
  have hr_real : (0 : ℝ) < r := Nat.cast_pos.mpr hr_pos
  by_cases hn_small : n < 4 * r
  · have hle_turan : ((completePartiteGraph π).edgeFinset.card : ℝ) ≤
        ((SimpleGraph.turanGraph n r).edgeFinset.card : ℝ) := by
      exact_mod_cast turanGraph_edgeFinset_card_of_rPartition hR
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp only [CharP.cast_eq_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_div, sub_zero, add_zero]
      exact hle_turan
    · have hn_lt : (n : ℝ) < 4 * (r : ℝ) := by exact_mod_cast hn_small
      have hdiv_lt : (n : ℝ) ^ 2 / (16 * (r : ℝ) ^ 2) < 1 :=
        (div_lt_one (by positivity)).mpr (by nlinarith)
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
      linarith
  · push Not at hn_small
    have hn_ge8 : 8 ≤ n := by omega
    have hsum_card : ∑ R ∈ π, R.card = n := sum_card_of_partition hR.2.2.1 hR.2.2.2
    have hπ_ne : π.Nonempty := by
      by_contra hem; rw [Finset.not_nonempty_iff_eq_empty] at hem
      rw [hem, Finset.sum_empty] at hsum_card; omega
    have hex_Q : ∃ Q ∈ π, (n : ℝ) / (r : ℝ) ≤ (Q.card : ℝ) := by
      by_contra hno; push Not at hno
      have hlt := Finset.sum_lt_sum_of_nonempty hπ_ne hno
      have hsum_r : ∑ R ∈ π, (R.card : ℝ) = (n : ℝ) := by exact_mod_cast hsum_card
      rw [hsum_r, Finset.sum_const, nsmul_eq_mul] at hlt
      have hmul := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hR.1)
        (by positivity : 0 ≤ (n : ℝ) / r)
      rw [mul_div_cancel₀ _ hr_real.ne'] at hmul; linarith
    obtain ⟨Q, hQ_mem, hQ_ge⟩ := hex_Q
    suffices hstep : ∃ π' : Finset (Finset (Fin n)), IsRPartition n r π' ∧
        ((n : ℝ) ^ 2 / (16 * (r : ℝ) ^ 2) - (n : ℝ)) ≤
          ((completePartiteGraph π').edgeFinset.card : ℝ) -
            ((completePartiteGraph π).edgeFinset.card : ℝ) by
      obtain ⟨π', hπ'_part, hgap⟩ := hstep
      have hπ'_le : ((completePartiteGraph π').edgeFinset.card : ℝ) ≤
          ((SimpleGraph.turanGraph n r).edgeFinset.card : ℝ) := by
        exact_mod_cast turanGraph_edgeFinset_card_of_rPartition hπ'_part
      linarith
    by_cases hcard_eq : π.card = r
    · have hex_P : ∃ P ∈ π, (P.card : ℝ) < (n : ℝ) / (2 * (r : ℝ)) := by
        by_contra hno; push Not at hno; exact hnot_bal ⟨hR, hcard_eq, hno⟩
      obtain ⟨P, hP_mem, hP_lt⟩ := hex_P
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hdiv_lt : (n : ℝ) / (2 * (r : ℝ)) < (n : ℝ) / (r : ℝ) := by
        rw [div_lt_div_iff₀ (by positivity) hr_real]; nlinarith
      have hPQ_ne : P ≠ Q := fun heq ↦ by subst heq; linarith
      have hQP_lt : P.card < Q.card := Nat.cast_lt (α := ℝ).mp
        (hP_lt.trans_le (hdiv_lt.le.trans hQ_ge))
      obtain ⟨π', hπ'_part, he_le, hgap_nat⟩ :=
        exists_rPartition_move_of_lt hR hP_mem hQ_mem hPQ_ne hQP_lt
      let m := (Q.card - P.card) / 2
      let k := Nat.floor ((n : ℝ) / (4 * (r : ℝ)))
      have hk_le_m : k ≤ m := by
        have hk_real : (k : ℝ) ≤ (n : ℝ) / (4 * (r : ℝ)) := Nat.floor_le (by positivity)
        have hdiv_diff : (n : ℝ) / (r : ℝ) - (n : ℝ) / (2 * (r : ℝ)) =
            2 * ((n : ℝ) / (4 * (r : ℝ))) := by field_simp [hr_real.ne']; ring
        have h2k_lt : ((2 * k : ℕ) : ℝ) < ((Q.card - P.card : ℕ) : ℝ) := by
          rw [Nat.cast_sub hQP_lt.le]; push_cast; linarith
        exact (Nat.le_div_iff_mul_le zero_lt_two).mpr (by
          have : 2 * k < Q.card - P.card := Nat.cast_lt.mp h2k_lt
          omega)
      have hk_sq : (n : ℝ) ^ 2 / (16 * (r : ℝ) ^ 2) - (n : ℝ) ≤ (k : ℝ) ^ 2 := by
        have hk_gt := Nat.lt_floor_add_one ((n : ℝ) / (4 * (r : ℝ)))
        have hsq_lt : (n : ℝ) ^ 2 / (16 * (r : ℝ) ^ 2) < ((k : ℝ) + 1) ^ 2 := by
          rw [show (n : ℝ) ^ 2 / (16 * (r : ℝ) ^ 2) = ((n : ℝ) / (4 * (r : ℝ))) ^ 2 by ring]
          exact pow_lt_pow_left₀ hk_gt (by positivity) two_ne_zero
        have hk_le : (k : ℝ) ≤ (n : ℝ) / (4 * (r : ℝ)) := Nat.floor_le (by positivity)
        have h2k_le : 2 * (k : ℝ) ≤ (n : ℝ) / 4 := by
          have hr_r : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
          have hdiv8 : (n : ℝ) / (4 * (r : ℝ)) ≤ (n : ℝ) / 8 :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
          linarith
        have hn_ge8_r : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge8
        nlinarith
      have hm_ge_k : (k : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg k) (Nat.cast_le.mpr hk_le_m) 2
      have hgap_real : (m : ℝ) ^ 2 ≤ ((completePartiteGraph π').edgeFinset.card : ℝ) -
          ((completePartiteGraph π).edgeFinset.card : ℝ) := by
        have hnat : ((m ^ 2 : ℕ) : ℝ) ≤
            (((completePartiteGraph π').edgeFinset.card -
              (completePartiteGraph π).edgeFinset.card : ℕ) : ℝ) := Nat.cast_le.mpr hgap_nat
        rwa [Nat.cast_pow, Nat.cast_sub he_le] at hnat
      exact ⟨π', hπ'_part, by linarith⟩
    · have hcard_lt : π.card + 1 ≤ r := lt_of_le_of_ne hR.1 hcard_eq
      have hQ_ge4 : 4 ≤ Q.card := by
        have h1 : (4 : ℝ) ≤ (n : ℝ) / (r : ℝ) := by
          rw [le_div_iff₀ hr_real]; exact_mod_cast hn_small
        exact_mod_cast h1.trans hQ_ge
      obtain ⟨π', hπ'_part, he_le, hgap_nat⟩ :=
        exists_rPartition_split_of_card_lt hR hcard_lt hQ_mem hQ_ge4
      let m := Q.card / 2
      have hm_ge : (n : ℝ) / (4 * (r : ℝ)) ≤ (m : ℝ) := by
        have h1 : (Q.card : ℝ) / 2 - 1 < (m : ℝ) := by
          have : (Q.card : ℝ) < 2 * (m : ℝ) + 2 := by
            exact_mod_cast (by omega : Q.card < 2 * m + 2)
          linarith
        have hn_r_ge4 : (4 : ℝ) ≤ (n : ℝ) / (r : ℝ) := by
          rw [le_div_iff₀ hr_real]; exact_mod_cast hn_small
        have hdiv4 : (n : ℝ) / (4 * (r : ℝ)) = ((n : ℝ) / (r : ℝ)) / 4 := by ring
        linarith
      have hm_sq_real : (n : ℝ) ^ 2 / (16 * (r : ℝ) ^ 2) - (n : ℝ) ≤ (m : ℝ) ^ 2 := by
        have h1 : (n : ℝ) ^ 2 / (16 * (r : ℝ) ^ 2) ≤ (m : ℝ) ^ 2 := by
          have := pow_le_pow_left₀ (by positivity : 0 ≤ (n : ℝ) / (4 * (r : ℝ))) hm_ge 2
          linarith [show ((n : ℝ) / (4 * (r : ℝ))) ^ 2 = (n : ℝ) ^ 2 / (16 * (r : ℝ) ^ 2) by ring]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      have hgap_real : (m : ℝ) ^ 2 ≤ ((completePartiteGraph π').edgeFinset.card : ℝ) -
          ((completePartiteGraph π).edgeFinset.card : ℝ) := by
        have hnat : ((m ^ 2 : ℕ) : ℝ) ≤
            (((completePartiteGraph π').edgeFinset.card -
              (completePartiteGraph π).edgeFinset.card : ℕ) : ℝ) := Nat.cast_le.mpr hgap_nat
        rwa [Nat.cast_pow, Nat.cast_sub he_le] at hnat
      exact ⟨π', hπ'_part, by linarith⟩

private lemma exp_ten_pow_ten_le_of_ge {n : ℕ}
    (hn : Nat.ceil (Real.exp ((10 : ℝ) ^ 10)) + 1 ≤ n) :
    Real.exp ((10 : ℝ) ^ 10) ≤ (n : ℝ) ∧ 3 ≤ n ∧ (10 : ℝ) ^ 10 ≤ Real.log n := by
  have hexp_le : Real.exp ((10 : ℝ) ^ 10) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (Real.exp ((10 : ℝ) ^ 10)) ≤ n))
  have h3 : (3 : ℝ) ≤ (n : ℝ) :=
    (le_trans (by norm_num : (3 : ℝ) ≤ (10 : ℝ) ^ 10 + 1)
      (Real.add_one_le_exp ((10 : ℝ) ^ 10))).trans hexp_le
  exact ⟨hexp_le, Nat.cast_le.mp h3, (Real.le_log_iff_exp_le (by positivity)).mpr hexp_le⟩

private lemma mul_log_pow_le_of_exp_le {c k n : ℕ} (hk7 : k ≤ 7) (hc : c ≤ 128)
    (hn : Real.exp ((10 : ℝ) ^ 10) ≤ (n : ℝ)) : (c : ℝ) * (Real.log n) ^ k ≤ (n : ℝ) := by
  have hn1 : 1 ≤ n := by
    exact_mod_cast (Real.one_le_exp (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ 10)).trans hn
  have hlog_ge : (10 : ℝ) ^ 10 ≤ Real.log n :=
    (Real.le_log_iff_exp_le (Nat.cast_pos.mpr hn1)).mpr hn
  have hlog_ge1 : (1 : ℝ) ≤ Real.log n := le_trans (by norm_num) hlog_ge
  have h8 : (Real.log n) ^ 8 ≤ (8 : ℝ) ^ 8 * (n : ℝ) := by
    have hy : Real.log n / 8 ≤ Real.exp (Real.log n / 8) := by
      linarith [Real.add_one_le_exp (Real.log n / 8)]
    have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ Real.log n / 8) hy 8
    rw [← Real.exp_nat_mul, show (8 : ℕ) * (Real.log n / 8) = Real.log n by ring,
      Real.exp_log (Nat.cast_pos.mpr hn1), div_pow, div_le_iff₀ (by positivity)] at hpow
    linarith
  have hc_real : (c : ℝ) ≤ 128 := by exact_mod_cast hc
  have hlog_pos : 0 < Real.log n := lt_of_lt_of_le (by positivity) hlog_ge
  have hnum : (128 : ℝ) * (8 : ℝ) ^ 8 ≤ (10 : ℝ) ^ 10 := by norm_num
  have hprod : (c : ℝ) * (Real.log n) ^ 7 * Real.log n ≤ (n : ℝ) * Real.log n := calc
    (c : ℝ) * (Real.log n) ^ 7 * Real.log n = (c : ℝ) * (Real.log n) ^ 8 := by ring
    _ ≤ 128 * ((8 : ℝ) ^ 8 * (n : ℝ)) := by gcongr
    _ = (128 * (8 : ℝ) ^ 8) * (n : ℝ) := by ring
    _ ≤ (10 : ℝ) ^ 10 * (n : ℝ) := mul_le_mul_of_nonneg_right hnum (Nat.cast_nonneg n)
    _ ≤ Real.log n * (n : ℝ) := mul_le_mul_of_nonneg_right hlog_ge (Nat.cast_nonneg n)
    _ = (n : ℝ) * Real.log n := mul_comm _ _
  have h7 := le_of_mul_le_mul_right hprod hlog_pos
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlog_ge1 hk7) (Nat.cast_nonneg c)).trans h7

/-- For `n ≥ 3` and `1 ≤ r ≤ log n`, the number of unbalanced `r`-partitions of `Fin n` is at most
`2 ^ (2 * n * log n)`. -/
theorem unbalancedPartitions_card_le {n r : ℕ} (hn3 : 3 ≤ n) (hr1 : 1 ≤ r)
    (hr_log : (r : ℝ) ≤ Real.log n) :
    ((unbalancedPartitions n r).card : ℝ) ≤ (2 : ℝ) ^ (2 * (n : ℝ) * Real.log n) := by
  have h1 : ((unbalancedPartitions n r).card : ℝ) ≤ (r : ℝ) ^ n := by
    exact_mod_cast (Finset.card_le_card (unbalancedPartitions_subset_rPartitions n r)).trans
      (card_rPartitions_le n r)
  have hlog_gt1 : 1 < Real.log n := by
    have hexp1 : Real.exp 1 < (n : ℝ) :=
      lt_of_lt_of_le (Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 3))
        (by exact_mod_cast hn3)
    exact (Real.lt_log_iff_exp_lt (by positivity)).mpr hexp1
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have hlog_r_le : Real.log r ≤ Real.log n :=
    (Real.log_le_log hr_pos hr_log).trans
      (by linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans hlog_gt1)])
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hr_le : (r : ℝ) ≤ (2 : ℝ) ^ (2 * Real.log n) := by
    calc
      (r : ℝ) = Real.exp (Real.log r) := (Real.exp_log hr_pos).symm
      _ ≤ Real.exp (Real.log n) := Real.exp_le_exp.mpr hlog_r_le
      _ ≤ Real.exp (2 * Real.log 2 * Real.log n) := by
        refine Real.exp_le_exp.mpr ?_
        have h1' : 1 ≤ 2 * Real.log 2 := by linarith
        nlinarith
      _ = (2 : ℝ) ^ (2 * Real.log n) := by rw [Real.rpow_def_of_pos zero_lt_two]; ring_nf
  calc
    ((unbalancedPartitions n r).card : ℝ) ≤ (r : ℝ) ^ n := h1
    _ ≤ ((2 : ℝ) ^ (2 * Real.log n)) ^ n := pow_le_pow_left₀ hr_pos.le hr_le n
    _ = (2 : ℝ) ^ (2 * (n : ℝ) * Real.log n) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; congr 1; ring

private lemma choose_sum_le_pow_sq {n T : ℕ} (hn : 2 ≤ n) :
    ∑ t ∈ Finset.range (T + 1), (n.choose 2).choose t ≤ (n ^ 2) ^ T := by
  have hch_le : n.choose 2 ≤ n ^ 2 / 2 := by
    have h2 : 2 * n.choose 2 = n * (n - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
    have hle_sq : n.choose 2 * 2 ≤ n ^ 2 := by
      calc n.choose 2 * 2 = 2 * n.choose 2 := Nat.mul_comm _ _
        _ = n * (n - 1) := h2
        _ ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
        _ = n ^ 2 := (sq n).symm
    exact (Nat.le_div_iff_mul_le zero_lt_two).mpr hle_sq
  have hn2_ge1 : 1 ≤ n ^ 2 / 2 :=
    (Nat.le_div_iff_mul_le zero_lt_two).mpr (by nlinarith)
  have hterm : ∀ t ∈ Finset.range (T + 1), (n.choose 2).choose t ≤ (n ^ 2 / 2) ^ T := fun t ht ↦
    ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hch_le t)).trans
      (Nat.pow_le_pow_right hn2_ge1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)))
  have hT_pow : T + 1 ≤ 2 ^ T := Nat.lt_two_pow_self
  calc
    ∑ t ∈ Finset.range (T + 1), (n.choose 2).choose t
      ≤ (T + 1) * (n ^ 2 / 2) ^ T := by
        simpa [Finset.sum_const, Finset.card_range, smul_eq_mul] using Finset.sum_le_sum hterm
    _ ≤ 2 ^ T * (n ^ 2 / 2) ^ T := Nat.mul_le_mul_right _ hT_pow
    _ = (2 * (n ^ 2 / 2)) ^ T := (mul_pow 2 (n ^ 2 / 2) T).symm
    _ ≤ (n ^ 2) ^ T := Nat.pow_le_pow_left (Nat.mul_div_le _ 2) T

/-- **Lemma 6.5:** For sufficiently large `n` and
all `r` with `2 ≤ r ≤ log n`, the number of graphs `G` on `Fin n` satisfying
`e(G \ K_π) ≤ n ^ 2 / (r * log n) ^ 2` for some unbalanced `r`-partition `π` is at most
`2 ^ (e(T_{n, r}) - n)`. -/
theorem lemma_number_graphs_close_to_unbalanced :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ r : ℕ, 2 ≤ r → (r : ℝ) ≤ Real.log n →
      ((graphsCloseToUnbalanced n r).card : ℝ) ≤
        (2 : ℝ) ^ ((SimpleGraph.turanNumber n r : ℝ) - (n : ℝ)) := by
  refine ⟨Nat.ceil (Real.exp ((10 : ℝ) ^ 10)) + 1, fun n hn r hr2 hr_log ↦ ?_⟩
  classical
  obtain ⟨hexp_le, hn3, hlog_ge⟩ := exp_ten_pow_ten_le_of_ge hn
  have hlog_pos : 0 < Real.log n := lt_of_lt_of_le (by positivity) hlog_ge
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  let T : ℕ := Nat.floor ((n : ℝ) ^ 2 / ((r : ℝ) * Real.log n) ^ 2)
  let F : Finset (Finset (Fin n)) → Finset (SimpleGraph (Fin n)) := fun π ↦
    Finset.univ.filter fun G : SimpleGraph (Fin n) ↦
      ((G \ completePartiteGraph π).edgeFinset.card : ℝ) ≤
        (n : ℝ) ^ 2 / ((r : ℝ) * Real.log n) ^ 2
  have hcover : graphsCloseToUnbalanced n r ⊆ (unbalancedPartitions n r).biUnion F := fun G hG ↦ by
    rw [mem_graphsCloseToUnbalanced_iff] at hG
    obtain ⟨π, hπ, hle⟩ := hG
    exact Finset.mem_biUnion.mpr ⟨π, hπ, Finset.mem_filter.mpr ⟨Finset.mem_univ G, hle⟩⟩
  let B : Finset (Finset (Sym2 (Fin n))) :=
    (Finset.range (T + 1)).biUnion fun t ↦ (⊤ : SimpleGraph (Fin n)).edgeFinset.powersetCard t
  have hB_card : B.card ≤ (n ^ 2) ^ T := by
    have h1 := (Finset.card_biUnion_le : B.card ≤ _)
    have h2 : ∀ t, ((⊤ : SimpleGraph (Fin n)).edgeFinset.powersetCard t).card =
        (n.choose 2).choose t := fun t ↦ by
      rw [Finset.card_powersetCard, SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
        Fintype.card_fin]
    simp_rw [h2] at h1
    exact h1.trans (choose_sum_le_pow_sq (by omega))
  have hF_le : ∀ π : Finset (Finset (Fin n)),
      ((F π).card : ℝ) ≤
        (2 : ℝ) ^ ((completePartiteGraph π).edgeFinset.card +
          4 * (n : ℝ) ^ 2 / ((r : ℝ) ^ 2 * Real.log n)) := fun π ↦ by
    let subK := Finset.univ.filter fun H : SimpleGraph (Fin n) ↦ H ≤ completePartiteGraph π
    have hsubF : F π ⊆ (B ×ˢ subK).image
        (fun p ↦ SimpleGraph.fromEdgeSet (p.1 : Set (Sym2 (Fin n))) ⊔ p.2) := fun G hG ↦ by
      rw [Finset.mem_filter] at hG
      refine Finset.mem_image.mpr ⟨((G \ completePartiteGraph π).edgeFinset,
          G ⊓ completePartiteGraph π), Finset.mem_product.mpr ⟨Finset.mem_biUnion.mpr
            ⟨_, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hG.2)),
              Finset.mem_powersetCard.mpr ⟨fun e he ↦ by
                rw [SimpleGraph.mem_edgeFinset] at he ⊢; exact SimpleGraph.edgeSet_mono le_top he,
                rfl⟩⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, inf_le_right⟩⟩, ?_⟩
      rw [SimpleGraph.coe_edgeFinset, SimpleGraph.fromEdgeSet_edgeSet]
      ext u v; simp only [SimpleGraph.sup_adj, SimpleGraph.sdiff_adj, SimpleGraph.inf_adj]; tauto
    have hF_nat : (F π).card ≤ B.card * subK.card :=
      (Finset.card_le_card hsubF).trans (Finset.card_image_le.trans (Finset.card_product _ _).le)
    have hB_pow : (B.card : ℝ) ≤ (2 : ℝ) ^ (4 * (n : ℝ) ^ 2 / ((r : ℝ) ^ 2 * Real.log n)) := by
      have hB1 : (B.card : ℝ) ≤ ((n : ℝ) ^ 2) ^ T := by exact_mod_cast hB_card
      have hT_le : (T : ℝ) ≤ (n : ℝ) ^ 2 / ((r : ℝ) * Real.log n) ^ 2 :=
        Nat.floor_le (by positivity)
      have hlog2 : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
      have hB2 : ((n : ℝ) ^ 2) ^ T = Real.exp (2 * (T : ℝ) * Real.log n) := by
        rw [← pow_mul, ← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity)]
        congr 1; push_cast; ring
      have hexp_le' : 2 * (T : ℝ) * Real.log n ≤
          (4 * (n : ℝ) ^ 2 / ((r : ℝ) ^ 2 * Real.log n)) * Real.log 2 := by
        calc
          2 * (T : ℝ) * Real.log n ≤ 2 * ((n : ℝ) ^ 2 / ((r : ℝ) * Real.log n) ^ 2) *
              Real.log n := by gcongr
          _ = (2 * (n : ℝ) ^ 2 / ((r : ℝ) ^ 2 * Real.log n)) * 1 := by
            field_simp [hr_pos.ne', hlog_pos.ne']
          _ ≤ (2 * (n : ℝ) ^ 2 / ((r : ℝ) ^ 2 * Real.log n)) * (2 * Real.log 2) := by
            gcongr; linarith
          _ = (4 * (n : ℝ) ^ 2 / ((r : ℝ) ^ 2 * Real.log n)) * Real.log 2 := by ring
      rw [hB2] at hB1
      refine hB1.trans ((Real.exp_le_exp.mpr hexp_le').trans_eq ?_)
      rw [Real.rpow_def_of_pos zero_lt_two, mul_comm (Real.log 2)]
    calc
      ((F π).card : ℝ) ≤ (B.card : ℝ) * (subK.card : ℝ) := by exact_mod_cast hF_nat
      _ = (B.card : ℝ) * (2 : ℝ) ^ ((completePartiteGraph π).edgeFinset.card : ℝ) := by
        rw [card_graphs_le_completePartiteGraph π]; push_cast; rw [Real.rpow_natCast]
      _ ≤ (2 : ℝ) ^ (4 * (n : ℝ) ^ 2 / ((r : ℝ) ^ 2 * Real.log n)) *
            (2 : ℝ) ^ ((completePartiteGraph π).edgeFinset.card : ℝ) := by gcongr
      _ = (2 : ℝ) ^ ((completePartiteGraph π).edgeFinset.card +
            4 * (n : ℝ) ^ 2 / ((r : ℝ) ^ 2 * Real.log n)) := by
        rw [← Real.rpow_add zero_lt_two]; ring_nf
  have hr_2n := unbalancedPartitions_card_le hn3 (by omega : 1 ≤ r) hr_log
  have hterm_le : ∀ π ∈ unbalancedPartitions n r, ((F π).card : ℝ) ≤
      (2 : ℝ) ^ (((SimpleGraph.turanGraph n r).edgeFinset.card : ℝ) -
        (n : ℝ) ^ 2 / (16 * (r : ℝ) ^ 2) + (n : ℝ) +
        4 * (n : ℝ) ^ 2 / ((r : ℝ) ^ 2 * Real.log n)) := fun π hπ ↦
    (hF_le π).trans (Real.rpow_le_rpow_of_exponent_le one_le_two
      (by linarith [fact_unbalanced_partition hr2 hπ]))
  have hsum_le : ((graphsCloseToUnbalanced n r).card : ℝ) ≤
      ((unbalancedPartitions n r).card : ℝ) *
        (2 : ℝ) ^ (((SimpleGraph.turanGraph n r).edgeFinset.card : ℝ) -
          (n : ℝ) ^ 2 / (16 * (r : ℝ) ^ 2) + (n : ℝ) +
          4 * (n : ℝ) ^ 2 / ((r : ℝ) ^ 2 * Real.log n)) := by
    have hc : ((graphsCloseToUnbalanced n r).card : ℝ) ≤
        ∑ π ∈ unbalancedPartitions n r, ((F π).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    exact hc.trans ((Finset.sum_le_sum hterm_le).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]))
  have hexp_bound :
      2 * (n : ℝ) * Real.log n + (((SimpleGraph.turanGraph n r).edgeFinset.card : ℝ) -
        (n : ℝ) ^ 2 / (16 * (r : ℝ) ^ 2) + (n : ℝ) +
        4 * (n : ℝ) ^ 2 / ((r : ℝ) ^ 2 * Real.log n)) ≤
        ((SimpleGraph.turanGraph n r).edgeFinset.card : ℝ) - (n : ℝ) := by
    have hlog_ge128 : 128 ≤ Real.log n := le_trans (by norm_num) hlog_ge
    have h4_le : 4 * (n : ℝ) ^ 2 / ((r : ℝ) ^ 2 * Real.log n) ≤
        (n : ℝ) ^ 2 / (32 * (r : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hnn : 0 ≤ (n : ℝ) ^ 2 * (r : ℝ) ^ 2 := by positivity
      nlinarith
    have hpow3 : ((128 : ℕ) : ℝ) * (Real.log n) ^ 3 ≤ (n : ℝ) :=
      mul_log_pow_le_of_exp_le (by norm_num) le_rfl hexp_le
    push_cast at hpow3
    have hr_sq : (r : ℝ) ^ 2 ≤ (Real.log n) ^ 2 := pow_le_pow_left₀ hr_pos.le hr_log 2
    have hlog_ge1 : 1 ≤ Real.log n := le_trans (by norm_num) hlog_ge
    have h2n_le : 2 * (n : ℝ) ≤ 2 * (n : ℝ) * Real.log n :=
      le_mul_of_one_le_right (by positivity) hlog_ge1
    have hrem : 2 * (n : ℝ) + 2 * (n : ℝ) * Real.log n ≤ (n : ℝ) ^ 2 / (32 * (r : ℝ) ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      calc
        (2 * (n : ℝ) + 2 * (n : ℝ) * Real.log n) * (32 * (r : ℝ) ^ 2)
          ≤ (2 * (n : ℝ) * Real.log n + 2 * (n : ℝ) * Real.log n) *
              (32 * (Real.log n) ^ 2) :=
            mul_le_mul (add_le_add h2n_le le_rfl)
              (mul_le_mul_of_nonneg_left hr_sq (by norm_num)) (by positivity) (by positivity)
        _ = (n : ℝ) * (128 * (Real.log n) ^ 3) := by ring
        _ ≤ (n : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_left hpow3 (Nat.cast_nonneg n)
        _ = (n : ℝ) ^ 2 := by ring
    have hhalf : (n : ℝ) ^ 2 / (32 * (r : ℝ) ^ 2) + (n : ℝ) ^ 2 / (32 * (r : ℝ) ^ 2) =
        (n : ℝ) ^ 2 / (16 * (r : ℝ) ^ 2) := by ring
    linarith
  calc
    ((graphsCloseToUnbalanced n r).card : ℝ)
      ≤ (2 : ℝ) ^ (2 * (n : ℝ) * Real.log n) *
          (2 : ℝ) ^ (((SimpleGraph.turanGraph n r).edgeFinset.card : ℝ) -
            (n : ℝ) ^ 2 / (16 * (r : ℝ) ^ 2) + (n : ℝ) +
            4 * (n : ℝ) ^ 2 / ((r : ℝ) ^ 2 * Real.log n)) :=
        hsum_le.trans (mul_le_mul_of_nonneg_right hr_2n (Real.rpow_nonneg zero_le_two _))
    _ = (2 : ℝ) ^ (2 * (n : ℝ) * Real.log n +
          (((SimpleGraph.turanGraph n r).edgeFinset.card : ℝ) -
            (n : ℝ) ^ 2 / (16 * (r : ℝ) ^ 2) + (n : ℝ) +
            4 * (n : ℝ) ^ 2 / ((r : ℝ) ^ 2 * Real.log n))) :=
        (Real.rpow_add zero_lt_two _ _).symm
    _ ≤ (2 : ℝ) ^ (((SimpleGraph.turanGraph n r).edgeFinset.card : ℝ) - (n : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two hexp_bound

end Unbalanced

end Papers.arxiv_1910_09208

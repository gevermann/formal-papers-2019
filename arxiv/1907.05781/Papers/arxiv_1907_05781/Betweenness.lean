module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alberto Roverato and Robert Castelo, "Path Weights in Concentration Graphs", arXiv:1907.05781v2,
https://arxiv.org/abs/1907.05781 (Biometrika, 107:705-722, 2020, DOI: 10.1093/biomet/asaa010).
Original paper copyright (c) 2019–2020 Alberto Roverato and Robert Castelo, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_1907_05781.InflationFactor
public import Papers.arxiv_1907_05781.PathWeights

import Mathlib.Analysis.InnerProductSpace.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Path-Weight Betweenness Centrality, Partition Bounds, and Spectral Series

This module formalizes Section 7, the `k`-partition generalized inflation-factor bounds of
Section 3, the Neumann series and correlation-conditioning separation of Section 4, and a
concrete four-vertex non-tree signed-MTP₂ concentration graph witness for Roverato and Castelo,
`arXiv:1907.05781v2`.

## Main declarations

### Path-weight betweenness centrality (Section 7)
- `pairPathBetweenness`, `vertexBetweenness`, `normalizedBetweenness`:
  pairwise path-weight betweenness `B_{xy}(v)`, overall betweenness `B(v)` over unordered
  distinct pairs `{x, y} ⊆ V \ {v}`, and min-max normalized betweenness `B̃(v)`.
- `pairPathBetweenness_nonneg`, `pairPathBetweenness_le_one`,
  `vertexBetweenness_nonneg`, `normalizedBetweenness_nonneg`,
  `normalizedBetweenness_le_one`, `normalizedBetweenness_eq_one_of_isMax`,
  `normalizedBetweenness_eq_zero_of_isMin`: range and normalization identities.
- `pairPathBetweenness_symm`, `vertexBetweenness_eq_sum_powersetCard`,
  `vertexBetweenness_eq_sum_sym2`: symmetry in `(x, y)` and unordered-pair forms
  over `(Finset.univ.erase v).powersetCard 2` and `(Finset.univ.erase v).sym2`.
- `pairPathBetweenness_diagonal_mul_mul_diagonal`,
  `vertexBetweenness_diagonal_mul_mul_diagonal`,
  `normalizedBetweenness_diagonal_mul_mul_diagonal`,
  `pairPathBetweenness_inflatedCorrMatrix`,
  `vertexBetweenness_inflatedCorrMatrix`,
  `pairPathBetweenness_corrMatrix`,
  `vertexBetweenness_corrMatrix`,
  `pathWeight_div_cov_diagonal_mul_mul_diagonal`: invariance of `B_{xy}(v)`,
  `B(v)`, `B̃(v)`, and single-path relative shares under diagonal scale transformations `Δ S Δ`.
- `pairPathBetweenness_eq_div_of_signed_mtp2`: signed MTP₂ simplification
  expressing `B_{xy}(v)` as the signed proportion of `ϱ^V_{xy}`, `σ_{xy}`, and `ρ_{xy}`
  carried by paths passing through `v`.

### Multi-block partition bounds and Section 4 remarks
- `det_biUnion_le_prod_principalSubmatrix`,
  `det_le_prod_principalSubmatrix_of_partition`,
  `prod_partialCov_le_det_of_partition`,
  `one_le_prod_det_div_det_of_partition`,
  `one_le_det_div_prod_partialCov_of_partition`,
  `one_le_prod_diag_div_det`: `k`-partition Hadamard-Fischer and global
  collinearity bounds (Section 3).
- `isHermitian_partialCorrMatrix`,
  `tendsto_pow_partialCorrMatrix_zero`,
  `hasSum_pow_partialCorrMatrix_inflatedCorrMatrix`: Neumann series expansion
  `Ω^V = ∑_{k=0}^∞ R^k` when the spectral radius of `R` is strictly less than `1` (Section 4).
- `exists_posDef_corrMatrix_partialCov_ne_partialCov_corrMatrix`: witness showing
  `Ω_{[A|Aᶜ]} ≠ Ω_{AA·Aᶜ}` in general (Section 4).

### Concrete non-tree signed-MTP₂ concentration graph witness
- `sampleCycleGraph`, `sampleCyclePrecision`, `sampleCycleCov`,
  `sampleCyclePrecision_posDef`, `sampleCycleCov_inv`,
  `sampleCyclePrecision_isAdaptedTo`, `not_sampleCycleGraph_isTree`,
  `sampleCycleGraph_not_mtp2`, `sampleCycleCov_signed_mtp2`,
  `sampleCycleGraph_chordless_path_and_non_chordless_path`,
  `sampleCycleCov_betweenness_order`: non-degenerate `4`-vertex concentration graph
  (leaf `0` attached to triangle `{1, 2, 3}`) with explicit precision and covariance matrices
  verifying non-tree structure, chordless and non-chordless paths, non-MTP₂ signed MTP₂
  structure, and nontrivial betweenness ordering `B(0) = 0 < B(2) < B(1)`.

## Source correspondence

- Section 3:
  `det_le_prod_principalSubmatrix_of_partition`,
  `prod_partialCov_le_det_of_partition`,
  `one_le_prod_det_div_det_of_partition`,
  `one_le_det_div_prod_partialCov_of_partition`,
  `one_le_prod_diag_div_det`.
- Section 4:
  `tendsto_pow_partialCorrMatrix_zero`,
  `hasSum_pow_partialCorrMatrix_inflatedCorrMatrix`,
  `exists_posDef_corrMatrix_partialCov_ne_partialCov_corrMatrix`.
- Section 7, Eq. (28):
  `pairPathBetweenness`, `vertexBetweenness`, `normalizedBetweenness`,
  `vertexBetweenness_eq_sum_powersetCard`, `vertexBetweenness_eq_sum_sym2`,
  `vertexBetweenness_diagonal_mul_mul_diagonal`,
  `normalizedBetweenness_diagonal_mul_mul_diagonal`,
  `pathWeight_div_cov_diagonal_mul_mul_diagonal`,
  `pairPathBetweenness_eq_div_of_signed_mtp2`, and `sampleCycleGraph`.
-/

public section

open Matrix
open scoped Matrix Papers.arxiv_1907_05781

namespace Papers.arxiv_1907_05781

section BetweennessDefs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Pairwise path-weight betweenness `B_{xy}(v)` of a vertex `v` between endpoints `x` and `y`
in a simple graph `G` relative to a weight matrix `W`. Defaults to `0` when the denominator
vanishes (e.g. when `x` and `y` are disconnected or all path weights vanish). -/
noncomputable def pairPathBetweenness (W : Matrix V V ℝ) (G : SimpleGraph V)
    [DecidableRel G.Adj] (x y v : V) : ℝ :=
  (∑ p : G.Path x y, if v ∈ vertexFinset p.1 then |pathWeight W p.1| else 0) /
    (∑ p : G.Path x y, |pathWeight W p.1|)

/-- Definitional expansion of `pairPathBetweenness`. -/
theorem pairPathBetweenness_def (W : Matrix V V ℝ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y v : V) :
    pairPathBetweenness W G x y v =
      (∑ p : G.Path x y, if v ∈ vertexFinset p.1 then |pathWeight W p.1| else 0) /
        (∑ p : G.Path x y, |pathWeight W p.1|) := by rfl

/-- Overall path-weight betweenness centrality `B(v) = ∑ B_{xy}(v)` summed over unordered
distinct pairs `{x, y} ⊆ V \ {v}` (written symmetrically with factor `1 / 2`). -/
noncomputable def vertexBetweenness (W : Matrix V V ℝ) (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : ℝ :=
  (1 / 2 : ℝ) *
    ∑ x ∈ Finset.univ.erase v, ∑ y ∈ Finset.univ.erase v, pairPathBetweenness W G x y v

/-- Definitional expansion of `vertexBetweenness`. -/
theorem vertexBetweenness_def (W : Matrix V V ℝ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) :
    vertexBetweenness W G v =
      (1 / 2 : ℝ) *
        ∑ x ∈ Finset.univ.erase v, ∑ y ∈ Finset.univ.erase v, pairPathBetweenness W G x y v := by
  rfl

/-- Min-max normalized path-weight betweenness centrality
`B̃(v) = (B(v) - B_min) / (B_max - B_min)`. -/
noncomputable def normalizedBetweenness (W : Matrix V V ℝ) (G : SimpleGraph V)
    [DecidableRel G.Adj] [Nonempty V] (v : V) : ℝ :=
  (vertexBetweenness W G v -
      Finset.univ.inf' Finset.univ_nonempty (vertexBetweenness W G)) /
    (Finset.univ.sup' Finset.univ_nonempty (vertexBetweenness W G) -
      Finset.univ.inf' Finset.univ_nonempty (vertexBetweenness W G))

/-- Definitional expansion of `normalizedBetweenness`. -/
theorem normalizedBetweenness_def (W : Matrix V V ℝ) (G : SimpleGraph V)
    [DecidableRel G.Adj] [Nonempty V] (v : V) :
    normalizedBetweenness W G v =
      (vertexBetweenness W G v -
          Finset.univ.inf' Finset.univ_nonempty (vertexBetweenness W G)) /
        (Finset.univ.sup' Finset.univ_nonempty (vertexBetweenness W G) -
          Finset.univ.inf' Finset.univ_nonempty (vertexBetweenness W G)) := by rfl

/-- Pairwise path-weight betweenness is always nonnegative. -/
theorem pairPathBetweenness_nonneg (W : Matrix V V ℝ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y v : V) :
    0 ≤ pairPathBetweenness W G x y v := by
  rw [pairPathBetweenness_def]
  refine div_nonneg ?_ ?_
  · refine Finset.sum_nonneg fun p _ ↦ ?_
    split_ifs <;> positivity
  · exact Finset.sum_nonneg fun p _ ↦ abs_nonneg _

/-- Pairwise path-weight betweenness never exceeds `1`. -/
theorem pairPathBetweenness_le_one (W : Matrix V V ℝ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y v : V) :
    pairPathBetweenness W G x y v ≤ 1 := by
  rw [pairPathBetweenness_def]
  have hden_nonneg : 0 ≤ ∑ p : G.Path x y, |pathWeight W p.1| :=
    Finset.sum_nonneg fun p _ ↦ abs_nonneg _
  have hle : (∑ p : G.Path x y, if v ∈ vertexFinset p.1 then |pathWeight W p.1| else 0) ≤
      ∑ p : G.Path x y, |pathWeight W p.1| := by
    refine Finset.sum_le_sum fun p _ ↦ ?_
    split_ifs
    · exact le_rfl
    · exact abs_nonneg _
  by_cases hden0 : (∑ p : G.Path x y, |pathWeight W p.1|) = 0
  · rw [hden0, div_zero]; exact zero_le_one
  · exact (div_le_one (lt_of_le_of_ne hden_nonneg (Ne.symm hden0))).mpr hle

@[scoped simp]
theorem pairPathBetweenness_self_diag (W : Matrix V V ℝ) (G : SimpleGraph V)
    [DecidableRel G.Adj] {x v : V} (hxv : x ≠ v) :
    pairPathBetweenness W G x x v = 0 := by
  rw [pairPathBetweenness_def]
  have hnum : (∑ p : G.Path x x, if v ∈ vertexFinset p.1 then |pathWeight W p.1| else 0) = 0 := by
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have hp : p.1 = SimpleGraph.Walk.nil := (SimpleGraph.Walk.isPath_iff_nil.mp p.2).eq_nil
    have hnot : v ∉ vertexFinset p.1 := by
      rw [hp, mem_vertexFinset, SimpleGraph.Walk.support_nil, List.mem_singleton]
      exact hxv.symm
    simp [hnot]
  rw [hnum, zero_div]

/-- Overall vertex path-weight betweenness is always nonnegative. -/
theorem vertexBetweenness_nonneg (W : Matrix V V ℝ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) :
    0 ≤ vertexBetweenness W G v := by
  rw [vertexBetweenness_def]
  refine mul_nonneg (by norm_num) ?_
  exact Finset.sum_nonneg fun x _ ↦
    Finset.sum_nonneg fun y _ ↦ pairPathBetweenness_nonneg W G x y v

/-- Normalized path-weight betweenness is always nonnegative. -/
theorem normalizedBetweenness_nonneg (W : Matrix V V ℝ) (G : SimpleGraph V)
    [DecidableRel G.Adj] [Nonempty V] (v : V) :
    0 ≤ normalizedBetweenness W G v := by
  rw [normalizedBetweenness_def]
  have hmin : Finset.univ.inf' Finset.univ_nonempty (vertexBetweenness W G) ≤
      vertexBetweenness W G v :=
    Finset.inf'_le (vertexBetweenness W G) (Finset.mem_univ v)
  have hmax : Finset.univ.inf' Finset.univ_nonempty (vertexBetweenness W G) ≤
      Finset.univ.sup' Finset.univ_nonempty (vertexBetweenness W G) :=
    hmin.trans (Finset.le_sup' (vertexBetweenness W G) (Finset.mem_univ v))
  exact div_nonneg (sub_nonneg.mpr hmin) (sub_nonneg.mpr hmax)

/-- Normalized path-weight betweenness never exceeds `1`. -/
theorem normalizedBetweenness_le_one (W : Matrix V V ℝ) (G : SimpleGraph V)
    [DecidableRel G.Adj] [Nonempty V] (v : V) :
    normalizedBetweenness W G v ≤ 1 := by
  rw [normalizedBetweenness_def]
  have hle : vertexBetweenness W G v ≤
      Finset.univ.sup' Finset.univ_nonempty (vertexBetweenness W G) :=
    Finset.le_sup' (vertexBetweenness W G) (Finset.mem_univ v)
  have hmin_le : Finset.univ.inf' Finset.univ_nonempty (vertexBetweenness W G) ≤
      Finset.univ.sup' Finset.univ_nonempty (vertexBetweenness W G) :=
    (Finset.inf'_le (vertexBetweenness W G) (Finset.mem_univ v)).trans hle
  by_cases heq : Finset.univ.sup' Finset.univ_nonempty (vertexBetweenness W G) -
      Finset.univ.inf' Finset.univ_nonempty (vertexBetweenness W G) = 0
  · rw [heq, div_zero]; exact zero_le_one
  · exact (div_le_one (lt_of_le_of_ne (sub_nonneg.mpr hmin_le) (Ne.symm heq))).mpr
      (sub_le_sub_right hle _)

/-- A vertex achieving maximum betweenness (when the spread `B_max - B_min` is positive) has
normalized betweenness equal to `1`. -/
theorem normalizedBetweenness_eq_one_of_isMax (W : Matrix V V ℝ) (G : SimpleGraph V)
    [DecidableRel G.Adj] [Nonempty V]
    {v : V} (hspan : Finset.univ.inf' Finset.univ_nonempty (vertexBetweenness W G) <
      Finset.univ.sup' Finset.univ_nonempty (vertexBetweenness W G))
    (hmax : ∀ u : V, vertexBetweenness W G u ≤ vertexBetweenness W G v) :
    normalizedBetweenness W G v = 1 := by
  rw [normalizedBetweenness_def]
  have hsup : Finset.univ.sup' Finset.univ_nonempty (vertexBetweenness W G) =
      vertexBetweenness W G v :=
    le_antisymm (Finset.sup'_le _ _ fun u _ ↦ hmax u)
      (Finset.le_sup' (vertexBetweenness W G) (Finset.mem_univ v))
  rw [hsup]
  exact div_self (sub_ne_zero.mpr (hsup ▸ hspan.ne'))

/-- A vertex achieving minimum betweenness has normalized betweenness equal to `0`. -/
theorem normalizedBetweenness_eq_zero_of_isMin (W : Matrix V V ℝ) (G : SimpleGraph V)
    [DecidableRel G.Adj] [Nonempty V]
    {v : V} (hmin : ∀ u : V, vertexBetweenness W G v ≤ vertexBetweenness W G u) :
    normalizedBetweenness W G v = 0 := by
  rw [normalizedBetweenness_def]
  have hinf : Finset.univ.inf' Finset.univ_nonempty (vertexBetweenness W G) =
      vertexBetweenness W G v :=
    le_antisymm (Finset.inf'_le (vertexBetweenness W G) (Finset.mem_univ v))
      (Finset.le_inf' _ _ fun u _ ↦ hmin u)
  rw [hinf, sub_self, zero_div]

end BetweennessDefs

section BetweennessProperties

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma sum_offDiag_eq {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    (s : Finset α) (f : α → α → M) :
    ∑ p ∈ s.offDiag, f p.1 p.2 = ∑ x ∈ s, ∑ y ∈ s.erase x, f x y := by
  refine Finset.sum_finset_product s.offDiag s (fun x ↦ s.erase x) fun p ↦ ?_
  simp [Finset.mem_offDiag, Finset.mem_erase, and_comm, and_left_comm, ne_comm]

private lemma sum_offDiag_betweenness (W : Matrix V V ℝ) (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    ∑ x ∈ Finset.univ.erase v, ∑ y ∈ Finset.univ.erase v, pairPathBetweenness W G x y v =
      ∑ p ∈ (Finset.univ.erase v).offDiag, pairPathBetweenness W G p.1 p.2 v := by
  let A : Finset V := Finset.univ.erase v
  rw [sum_offDiag_eq A (fun x y ↦ pairPathBetweenness W G x y v)]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [← Finset.add_sum_erase A _ hx, pairPathBetweenness_self_diag W G (Finset.ne_of_mem_erase hx),
    zero_add]

/-- Path-reversal symmetry of pairwise path-weight betweenness for positive-definite matrices:
`B_{xy}(v) = B_{yx}(v)`. -/
theorem pairPathBetweenness_symm {S : Matrix V V ℝ} (hS : S.PosDef)
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y v : V) :
    pairPathBetweenness S G x y v = pairPathBetweenness S G y x v := by
  let revEquiv : G.Path x y ≃ G.Path y x :=
    { toFun := fun p ↦ ⟨p.1.reverse, p.2.reverse⟩
      invFun := fun q ↦ ⟨q.1.reverse, q.2.reverse⟩
      left_inv := fun p ↦ Subtype.ext (SimpleGraph.Walk.reverse_reverse p.1)
      right_inv := fun q ↦ Subtype.ext (SimpleGraph.Walk.reverse_reverse q.1) }
  have hsupp : ∀ p : G.Path x y, vertexFinset (revEquiv p).1 = vertexFinset p.1 := fun p ↦ by
    simp [revEquiv, vertexFinset_def, SimpleGraph.Walk.support_reverse]
  have hw : ∀ p : G.Path x y, pathWeight S (revEquiv p).1 = pathWeight S p.1 := fun p ↦
    pathWeight_reverse hS p.1
  rw [pairPathBetweenness_def, pairPathBetweenness_def]
  congr 1
  · refine Fintype.sum_equiv revEquiv
      (fun p ↦ if v ∈ vertexFinset p.1 then |pathWeight S p.1| else 0)
      (fun q ↦ if v ∈ vertexFinset q.1 then |pathWeight S q.1| else 0) fun p ↦ ?_
    simp only [hsupp p, hw p]
  · refine Fintype.sum_equiv revEquiv (fun p ↦ |pathWeight S p.1|) (fun q ↦ |pathWeight S q.1|)
      fun p ↦ ?_
    rw [hw p]

/-- `vertexBetweenness W G v` expressed over `2`-element subsets `{x, y} ⊆ V \ {v}`. -/
theorem vertexBetweenness_eq_sum_powersetCard (W : Matrix V V ℝ) (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    vertexBetweenness W G v =
      ∑ s ∈ (Finset.univ.erase v).powersetCard 2,
        s.sum (fun x ↦ (1 / 2 : ℝ) * s.sum (fun y ↦
          if x = y then 0 else pairPathBetweenness W G x y v)) := by
  let A : Finset V := Finset.univ.erase v
  have hdisj : ((A.powersetCard 2 : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint
      Finset.offDiag := by
    intro s₁ hs₁ s₂ hs₂ hne
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hs₁ hs₂
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    obtain ⟨hp₁x, hp₁y, hp₁ne⟩ := Finset.mem_offDiag.mp hp₁
    obtain ⟨hp₂x, hp₂y, _⟩ := Finset.mem_offDiag.mp hp₂
    have hsub₁ : {p.1, p.2} ⊆ s₁ :=
      Finset.insert_subset_iff.mpr ⟨hp₁x, Finset.singleton_subset_iff.mpr hp₁y⟩
    have hsub₂ : {p.1, p.2} ⊆ s₂ :=
      Finset.insert_subset_iff.mpr ⟨hp₂x, Finset.singleton_subset_iff.mpr hp₂y⟩
    have hcard : ({p.1, p.2} : Finset V).card = 2 := Finset.card_pair hp₁ne
    have heq₁ : {p.1, p.2} = s₁ := Finset.eq_of_subset_of_card_le hsub₁ (by rw [hcard, hs₁.2])
    have heq₂ : {p.1, p.2} = s₂ := Finset.eq_of_subset_of_card_le hsub₂ (by rw [hcard, hs₂.2])
    exact hne (heq₁.symm.trans heq₂)
  have hbiUnion : (A.powersetCard 2).biUnion Finset.offDiag = A.offDiag := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_powersetCard, Finset.mem_offDiag]
    constructor
    · rintro ⟨s, ⟨hsA, _⟩, hx, hy, hne⟩
      exact ⟨hsA hx, hsA hy, hne⟩
    · rintro ⟨hx, hy, hne⟩
      exact ⟨{p.1, p.2}, ⟨Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hy⟩,
        Finset.card_pair hne⟩, Finset.mem_insert_self _ _,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hne⟩
  rw [vertexBetweenness_def, sum_offDiag_betweenness, ← hbiUnion, Finset.sum_biUnion hdisj,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [sum_offDiag_eq s (fun x y ↦ pairPathBetweenness W G x y v), Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  congr 1
  rw [← Finset.add_sum_erase s _ hx]
  have hzero : (if x = x then (0 : ℝ) else pairPathBetweenness W G x x v) = 0 := by simp
  rw [hzero, zero_add]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  have hne : x ≠ y := (Finset.mem_erase.mp hy).1.symm
  simp [hne]

/-- For a positive-definite matrix `S`, `vertexBetweenness S G v` equals the sum of
`pairPathBetweenness S G x y v` over all unordered distinct pairs `s(x, y) ∈ (V \ {v}).sym2`. -/
theorem vertexBetweenness_eq_sum_sym2 {S : Matrix V V ℝ} (hS : S.PosDef)
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    vertexBetweenness S G v =
      ∑ e ∈ (Finset.univ.erase v).sym2 with ¬ e.IsDiag,
        Sym2.lift ⟨fun x y ↦ pairPathBetweenness S G x y v,
          fun x y ↦ pairPathBetweenness_symm hS G x y v⟩ e := by
  let A : Finset V := Finset.univ.erase v
  let T : Finset (Sym2 V) := A.sym2.filter (¬ ·.IsDiag)
  have hmaps : ∀ p ∈ A.offDiag, s(p.1, p.2) ∈ T := by
    intro p hp
    obtain ⟨hx, hy, hne⟩ := Finset.mem_offDiag.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mk_mem_sym2_iff.mpr ⟨hx, hy⟩,
      by simp [Sym2.mk_isDiag_iff, hne]⟩
  rw [vertexBetweenness_def, sum_offDiag_betweenness, Finset.mul_sum,
    ← Finset.sum_fiberwise_of_maps_to (g := fun p : V × V ↦ s(p.1, p.2)) hmaps
      (fun p ↦ (1 / 2 : ℝ) * pairPathBetweenness S G p.1 p.2 v)]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ x y =>
    have he' := Finset.mem_filter.mp he
    obtain ⟨hx, hy⟩ := Finset.mk_mem_sym2_iff.mp he'.1
    have hxy : x ≠ y := by simpa [Sym2.mk_isDiag_iff] using he'.2
    have hfib : (A.offDiag.filter fun p : V × V ↦ s(p.1, p.2) = s(x, y)) = {(x, y), (y, x)} := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hsym⟩
        rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (Prod.ext h1 h2)
        · exact Or.inr (Prod.ext h1 h2)
      · rintro (rfl | rfl)
        · exact ⟨⟨hx, hy, hxy⟩, rfl⟩
        · exact ⟨⟨hy, hx, hxy.symm⟩, Sym2.eq_swap⟩
    have hpair_ne : (x, y) ≠ (y, x) := fun h ↦ hxy (congrArg Prod.fst h)
    rw [hfib, Finset.sum_pair hpair_ne, Sym2.lift_mk, pairPathBetweenness_symm hS G y x v]
    ring

/-- Scale invariance of pairwise path-weight betweenness under invertible diagonal congruences:
`B_{xy}(v)(Δ S Δ) = B_{xy}(v)(S)`. -/
theorem pairPathBetweenness_diagonal_mul_mul_diagonal {S : Matrix V V ℝ} (hS : S.PosDef)
    {d : V → ℝ} (hd : ∀ u, d u ≠ 0) (G : SimpleGraph V) [DecidableRel G.Adj] (x y v : V) :
    pairPathBetweenness (diagonal d * S * diagonal d) G x y v =
      pairPathBetweenness S G x y v := by
  rw [pairPathBetweenness_def, pairPathBetweenness_def]
  have hterm : ∀ p : G.Path x y,
      |pathWeight (diagonal d * S * diagonal d) p.1| = |d x * d y| * |pathWeight S p.1| := by
    intro p
    rw [pathWeight_diagonal_mul_mul_diagonal hS hd p, abs_mul]
  have hnum :
      (∑ p : G.Path x y,
        if v ∈ vertexFinset p.1 then |pathWeight (diagonal d * S * diagonal d) p.1| else 0) =
      |d x * d y| *
        (∑ p : G.Path x y, if v ∈ vertexFinset p.1 then |pathWeight S p.1| else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs
    · exact hterm p
    · rw [mul_zero]
  have hden :
      (∑ p : G.Path x y, |pathWeight (diagonal d * S * diagonal d) p.1|) =
      |d x * d y| * (∑ p : G.Path x y, |pathWeight S p.1|) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ hterm p
  have hc_ne : |d x * d y| ≠ 0 := abs_ne_zero.mpr (mul_ne_zero (hd x) (hd y))
  rw [hnum, hden, mul_div_mul_left _ _ hc_ne]

/-- Scale invariance of overall vertex betweenness under diagonal congruences:
`B(v)(Δ S Δ) = B(v)(S)`. -/
theorem vertexBetweenness_diagonal_mul_mul_diagonal {S : Matrix V V ℝ} (hS : S.PosDef)
    {d : V → ℝ} (hd : ∀ u, d u ≠ 0) (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    vertexBetweenness (diagonal d * S * diagonal d) G v = vertexBetweenness S G v := by
  rw [vertexBetweenness_def, vertexBetweenness_def]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
    pairPathBetweenness_diagonal_mul_mul_diagonal hS hd G x y v

/-- Scale invariance of normalized betweenness under diagonal congruences:
`B̃(v)(Δ S Δ) = B̃(v)(S)`. -/
theorem normalizedBetweenness_diagonal_mul_mul_diagonal {S : Matrix V V ℝ} (hS : S.PosDef)
    {d : V → ℝ} (hd : ∀ u, d u ≠ 0) (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V]
    (v : V) :
    normalizedBetweenness (diagonal d * S * diagonal d) G v = normalizedBetweenness S G v := by
  have hfun : vertexBetweenness (diagonal d * S * diagonal d) G = vertexBetweenness S G :=
    funext fun u ↦ vertexBetweenness_diagonal_mul_mul_diagonal hS hd G u
  rw [normalizedBetweenness_def, normalizedBetweenness_def, hfun]

/-- `B_{xy}(v)(Ω^V) = B_{xy}(v)(S)`. -/
theorem pairPathBetweenness_inflatedCorrMatrix {S : Matrix V V ℝ} (hS : S.PosDef)
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y v : V) :
    pairPathBetweenness (inflatedCorrMatrix S) G x y v =
      pairPathBetweenness S G x y v := by
  rw [inflatedCorrMatrix_eq hS]
  exact pairPathBetweenness_diagonal_mul_mul_diagonal hS
    (fun u ↦ (Real.sqrt_pos.mpr hS.inv.diag_pos).ne') G x y v

/-- `B(v)(Ω^V) = B(v)(S)`. -/
theorem vertexBetweenness_inflatedCorrMatrix {S : Matrix V V ℝ} (hS : S.PosDef)
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    vertexBetweenness (inflatedCorrMatrix S) G v = vertexBetweenness S G v := by
  rw [inflatedCorrMatrix_eq hS]
  exact vertexBetweenness_diagonal_mul_mul_diagonal hS
    (fun u ↦ (Real.sqrt_pos.mpr hS.inv.diag_pos).ne') G v

/-- `B_{xy}(v)(Ω) = B_{xy}(v)(S)`. -/
theorem pairPathBetweenness_corrMatrix {S : Matrix V V ℝ} (hS : S.PosDef)
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y v : V) :
    pairPathBetweenness (corrMatrix S) G x y v = pairPathBetweenness S G x y v := by
  rw [corrMatrix_def]
  exact pairPathBetweenness_diagonal_mul_mul_diagonal hS
    (fun u ↦ inv_ne_zero (Real.sqrt_pos.mpr hS.diag_pos).ne') G x y v

/-- `B(v)(Ω) = B(v)(S)`. -/
theorem vertexBetweenness_corrMatrix {S : Matrix V V ℝ} (hS : S.PosDef)
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    vertexBetweenness (corrMatrix S) G v = vertexBetweenness S G v := by
  rw [corrMatrix_def]
  exact vertexBetweenness_diagonal_mul_mul_diagonal hS
    (fun u ↦ inv_ne_zero (Real.sqrt_pos.mpr hS.diag_pos).ne') G v

/-- Scale invariance of single-path relative contribution ratios:
`ω(p, Δ S Δ) / (Δ S Δ)_{xy} = ω(p, S) / S_{xy}` (hence equal across `S`, `Ω`, and `Ω^V`). -/
theorem pathWeight_div_cov_diagonal_mul_mul_diagonal {S : Matrix V V ℝ} (hS : S.PosDef)
    {d : V → ℝ} (hd : ∀ u, d u ≠ 0) {G : SimpleGraph V} {x y : V} (p : G.Path x y) :
    pathWeight (diagonal d * S * diagonal d) p.1 / (diagonal d * S * diagonal d) x y =
      pathWeight S p.1 / S x y := by
  have hden : d x * d y ≠ 0 := mul_ne_zero (hd x) (hd y)
  rw [pathWeight_diagonal_mul_mul_diagonal hS hd p, Matrix.mul_diagonal, Matrix.diagonal_mul,
    show d x * S x y * d y = (d x * d y) * S x y by ring, mul_div_mul_left _ _ hden]

/-- **Signed MTP₂ proportion identity**: when `S` is signed MTP₂ and `S⁻¹` is adapted to `G`, all
path weights between `x` and `y` share the same sign, so `B_{xy}(v)` equals the signed proportion
of `ϱ^V_{xy}`, `σ_{xy}`, and `ρ_{xy}` carried by paths through `v`. -/
theorem pairPathBetweenness_eq_div_of_signed_mtp2 {S : Matrix V V ℝ} (hS : S.PosDef)
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsAdaptedTo S⁻¹ G)
    (hsigned : ∃ δ : V → ℝ, (∀ u, δ u = 1 ∨ δ u = -1) ∧
      ∀ u w, u ≠ w → (diagonal δ * S⁻¹ * diagonal δ) u w ≤ 0)
    {x y : V} (v : V) :
    pairPathBetweenness (inflatedCorrMatrix S) G x y v =
        (∑ p : G.Path x y,
          if v ∈ vertexFinset p.1 then pathWeight (inflatedCorrMatrix S) p.1 else 0) /
          inflatedCorrMatrix S x y ∧
      pairPathBetweenness (inflatedCorrMatrix S) G x y v =
        (∑ p : G.Path x y, if v ∈ vertexFinset p.1 then pathWeight S p.1 else 0) / S x y ∧
      pairPathBetweenness (inflatedCorrMatrix S) G x y v =
        (∑ p : G.Path x y,
          if v ∈ vertexFinset p.1 then pathWeight (corrMatrix S) p.1 else 0) /
          corrMatrix S x y := by
  have hratio {d : V → ℝ} (hd : ∀ u, d u ≠ 0) :
      pairPathBetweenness S G x y v =
        (∑ p : G.Path x y,
          if v ∈ vertexFinset p.1 then pathWeight (diagonal d * S * diagonal d) p.1 else 0) /
          (diagonal d * S * diagonal d) x y := by
    let Γ := diagonal d * S * diagonal d
    have hΓ_pos : Γ.PosDef := posDef_diagonal_mul_mul_diagonal hS hd
    have hΓ_adapt : IsAdaptedTo Γ⁻¹ G := by
      rw [inv_diagonal_mul_mul_diagonal hS hd]
      exact hG.diagonal_mul_mul_diagonal _ _
    have hΓ_sum : Γ x y = ∑ p : G.Path x y, pathWeight Γ p.1 :=
      cov_eq_sum_pathWeight hΓ_pos G hΓ_adapt x y
    have hsame := signed_mtp2_pathWeight_same_sign hS hsigned (G := G) x y
    have hsgn_W : ∀ (W_fn : G.Path x y → ℝ),
        ((∀ p, 0 ≤ W_fn p) ∨ (∀ p, W_fn p ≤ 0)) →
        (∑ p : G.Path x y, if v ∈ vertexFinset p.1 then |W_fn p| else 0) /
          (∑ p : G.Path x y, |W_fn p|) =
        (∑ p : G.Path x y, if v ∈ vertexFinset p.1 then W_fn p else 0) /
          (∑ p : G.Path x y, W_fn p) := by
      intro W_fn hsign
      rcases hsign with hpos | hneg
      · have h1 : (∑ p : G.Path x y, if v ∈ vertexFinset p.1 then |W_fn p| else 0) =
            ∑ p : G.Path x y, if v ∈ vertexFinset p.1 then W_fn p else 0 := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          split_ifs
          · exact abs_of_nonneg (hpos p)
          · rfl
        have h2 : (∑ p : G.Path x y, |W_fn p|) = ∑ p : G.Path x y, W_fn p :=
          Finset.sum_congr rfl fun p _ ↦ abs_of_nonneg (hpos p)
        rw [h1, h2]
      · have h1 : (∑ p : G.Path x y, if v ∈ vertexFinset p.1 then |W_fn p| else 0) =
            -(∑ p : G.Path x y, if v ∈ vertexFinset p.1 then W_fn p else 0) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          split_ifs
          · exact abs_of_nonpos (hneg p)
          · simp
        have h2 : (∑ p : G.Path x y, |W_fn p|) = -(∑ p : G.Path x y, W_fn p) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun p _ ↦ abs_of_nonpos (hneg p)
        rw [h1, h2, neg_div_neg_eq]
    rw [← pairPathBetweenness_diagonal_mul_mul_diagonal hS hd G x y v, pairPathBetweenness_def]
    change (∑ p : G.Path x y, if v ∈ vertexFinset p.1 then |pathWeight Γ p.1| else 0) /
        (∑ p : G.Path x y, |pathWeight Γ p.1|) =
      (∑ p : G.Path x y, if v ∈ vertexFinset p.1 then pathWeight Γ p.1 else 0) / Γ x y
    rw [hΓ_sum]
    refine hsgn_W (fun p ↦ pathWeight Γ p.1) ?_
    rcases hsame with hpos | hneg
    · by_cases hxy : 0 ≤ d x * d y
      · left; intro p
        rw [pathWeight_diagonal_mul_mul_diagonal hS hd p]
        exact mul_nonneg hxy (hpos p)
      · right; intro p
        rw [pathWeight_diagonal_mul_mul_diagonal hS hd p]
        exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt (not_le.mp hxy)) (hpos p)
    · by_cases hxy : 0 ≤ d x * d y
      · right; intro p
        rw [pathWeight_diagonal_mul_mul_diagonal hS hd p]
        exact mul_nonpos_of_nonneg_of_nonpos hxy (hneg p)
      · left; intro p
        rw [pathWeight_diagonal_mul_mul_diagonal hS hd p]
        exact mul_nonneg_of_nonpos_of_nonpos (le_of_lt (not_le.mp hxy)) (hneg p)
  rw [pairPathBetweenness_inflatedCorrMatrix hS G x y v]
  refine ⟨?_, ?_, ?_⟩
  · rw [inflatedCorrMatrix_eq hS]
    exact hratio fun u ↦ (Real.sqrt_pos.mpr hS.inv.diag_pos).ne'
  · have h1 := hratio (d := fun _ ↦ 1) (fun _ ↦ one_ne_zero)
    simpa [Matrix.diagonal_one, Matrix.mul_one, Matrix.one_mul] using h1
  · rw [corrMatrix_def]
    exact hratio fun u ↦ inv_ne_zero (Real.sqrt_pos.mpr hS.diag_pos).ne'

end BetweennessProperties

section MultiBlockPartitionBounds

variable {V : Type*} [DecidableEq V]

/-- **Submatrix Hadamard-Fischer inequality** for a pairwise-disjoint collection of blocks
`P : Finset (Finset V)`: `det(S_{⋃ P, ⋃ P}) ≤ ∏ A ∈ P, det(S_{AA})`. -/
theorem det_biUnion_le_prod_principalSubmatrix {S : Matrix V V ℝ} (hS : S.PosDef)
    {P : Finset (Finset V)} (hdisj : (P : Set (Finset V)).PairwiseDisjoint id) :
    (principalSubmatrix S (P.biUnion id)).det ≤
      ∏ A ∈ P, (principalSubmatrix S A).det := by
  induction P using Finset.induction_on with
  | empty => rw [Finset.biUnion_empty, Finset.prod_empty, det_principalSubmatrix_empty]
  | @insert A P hAP ih =>
    have hP_disj : (P : Set (Finset V)).PairwiseDisjoint id :=
      hdisj.subset (Finset.subset_insert A P)
    have hdisj_AU : Disjoint A (P.biUnion id) := by
      rw [Finset.disjoint_biUnion_right]
      intro B hBP
      exact hdisj (Finset.mem_insert_self A P) (Finset.mem_insert_of_mem hBP)
        (fun h ↦ hAP (h ▸ hBP))
    have hIF := one_le_inflationFactor hS hdisj_AU
    have hpos : 0 < (principalSubmatrix S (A ∪ P.biUnion id)).det :=
      det_principalSubmatrix_pos hS (A ∪ P.biUnion id)
    rw [inflationFactor_def, one_le_div hpos] at hIF
    rw [Finset.biUnion_insert, Finset.prod_insert hAP]
    exact hIF.trans (mul_le_mul_of_nonneg_left (ih hP_disj)
      (det_principalSubmatrix_pos hS A).le)

section FintypePartition

variable [Fintype V]

/-- **`k`-partition Hadamard-Fischer upper bound**: for any partition `P` of `V`,
`det(S) ≤ ∏ A ∈ P, det(S_{AA})`. -/
theorem det_le_prod_principalSubmatrix_of_partition {S : Matrix V V ℝ} (hS : S.PosDef)
    {P : Finset (Finset V)} (hdisj : (P : Set (Finset V)).PairwiseDisjoint id)
    (hcov : P.biUnion id = Finset.univ) :
    S.det ≤ ∏ A ∈ P, (principalSubmatrix S A).det := by
  have h := det_biUnion_le_prod_principalSubmatrix hS hdisj
  rwa [hcov, det_principalSubmatrix_univ] at h

/-- **`k`-partition partial-covariance lower bound**: for any partition `P` of `V`,
`∏ A ∈ P, det(S_{AA·Aᶜ}) ≤ det(S)`. -/
theorem prod_partialCov_le_det_of_partition {S : Matrix V V ℝ} (hS : S.PosDef)
    {P : Finset (Finset V)} (hdisj : (P : Set (Finset V)).PairwiseDisjoint id)
    (hcov : P.biUnion id = Finset.univ) :
    ∏ A ∈ P, (partialCov S A Aᶜ).det ≤ S.det := by
  have hinv : S⁻¹.PosDef := hS.inv
  have hle := det_le_prod_principalSubmatrix_of_partition hinv hdisj hcov
  have hrec : (∏ A ∈ P, (principalSubmatrix S⁻¹ A).det)⁻¹ ≤ (S⁻¹.det)⁻¹ :=
    inv_anti₀ hinv.det_pos hle
  rw [det_nonsing_inv, Ring.inverse_eq_inv', inv_inv, ← Finset.prod_inv_distrib] at hrec
  refine le_of_eq_of_le ?_ hrec
  refine Finset.prod_congr rfl fun A _ ↦ ?_
  rw [partialCov_compl_eq_inv_principalSubmatrix hS A, det_nonsing_inv, Ring.inverse_eq_inv']

/-- The `k`-partition generalized inflation factor `(∏ A ∈ P, det(S_{AA})) / det(S)` is at
least `1`. -/
theorem one_le_prod_det_div_det_of_partition {S : Matrix V V ℝ} (hS : S.PosDef)
    {P : Finset (Finset V)} (hdisj : (P : Set (Finset V)).PairwiseDisjoint id)
    (hcov : P.biUnion id = Finset.univ) :
    1 ≤ (∏ A ∈ P, (principalSubmatrix S A).det) / S.det :=
  (one_le_div hS.det_pos).mpr (det_le_prod_principalSubmatrix_of_partition hS hdisj hcov)

/-- The dual `k`-partition inflation factor `det(S) / ∏ A ∈ P, det(S_{AA·Aᶜ})` is at least `1`. -/
theorem one_le_det_div_prod_partialCov_of_partition {S : Matrix V V ℝ} (hS : S.PosDef)
    {P : Finset (Finset V)} (hdisj : (P : Set (Finset V)).PairwiseDisjoint id)
    (hcov : P.biUnion id = Finset.univ) :
    1 ≤ S.det / ∏ A ∈ P, (partialCov S A Aᶜ).det := by
  have hpos : 0 < ∏ A ∈ P, (partialCov S A Aᶜ).det :=
    Finset.prod_pos fun A _ ↦ (posDef_partialCov hS disjoint_compl_right).det_pos
  exact (one_le_div hpos).mpr (prod_partialCov_le_det_of_partition hS hdisj hcov)

/-- Global collinearity bound `(∏ v, S_{vv}) / det(S) ≥ 1`. -/
theorem one_le_prod_diag_div_det {S : Matrix V V ℝ} (hS : S.PosDef) :
    1 ≤ (∏ v : V, S v v) / S.det :=
  (one_le_div hS.det_pos).mpr (det_le_prod_diag hS)

end FintypePartition

end MultiBlockPartitionBounds

section Section4NeumannAndConditionalCorr

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The zero-diagonal partial correlation matrix `R = partialCorrMatrix S` is Hermitian
(symmetric). -/
theorem isHermitian_partialCorrMatrix {S : Matrix V V ℝ} (hS : S.PosDef) :
    (partialCorrMatrix S).IsHermitian := by
  have h1 : (1 - partialCorrMatrix S).IsHermitian :=
    (posDef_one_sub_partialCorrMatrix hS).isHermitian
  have hR : partialCorrMatrix S = 1 - (1 - partialCorrMatrix S) := by simp
  rw [hR]
  exact isHermitian_one.sub h1

private lemma hasSum_finset_sum {ι α : Type*} [AddCommMonoid α]
    [TopologicalSpace α] [ContinuousAdd α] (s : Finset ι) {f : ι → ℕ → α} {a : ι → α}
    (hf : ∀ i ∈ s, HasSum (f i) (a i)) :
    HasSum (fun k ↦ ∑ i ∈ s, f i k) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma pow_partialCorrMatrix_apply {S : Matrix V V ℝ} (hS : S.PosDef)
    (u v : V) (k : ℕ) :
    (partialCorrMatrix S ^ k) u v =
      ∑ j : V,
        ((isHermitian_partialCorrMatrix hS).eigenvectorUnitary : Matrix V V ℝ) u j *
          Matrix.IsHermitian.eigenvalues (isHermitian_partialCorrMatrix hS) j ^ k *
          ((isHermitian_partialCorrMatrix hS).eigenvectorUnitary : Matrix V V ℝ) v j := by
  let hR : (partialCorrMatrix S).IsHermitian := isHermitian_partialCorrMatrix hS
  have hdiag :
      (diagonal (RCLike.ofReal ∘ hR.eigenvalues) : Matrix V V ℝ) ^ k =
        diagonal (fun j ↦ hR.eigenvalues j ^ k) := by
    rw [diagonal_pow]
    rfl
  have hk : partialCorrMatrix S ^ k =
      Unitary.conjStarAlgAut ℝ (Matrix V V ℝ) hR.eigenvectorUnitary
        (diagonal (fun j ↦ hR.eigenvalues j ^ k)) := by
    conv_lhs => rw [hR.spectral_theorem, ← map_pow, hdiag]
  rw [hk, Unitary.conjStarAlgAut_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_diagonal]
  simp [star_apply]

/-- Neumann limit for the partial correlation matrix: if all eigenvalues of
`R = partialCorrMatrix S` have absolute value strictly less than `1`, then `R ^ k → 0` entrywise
as `k → ∞`. -/
theorem tendsto_pow_partialCorrMatrix_zero {S : Matrix V V ℝ} (hS : S.PosDef)
    (heig : ∀ j : V, |Matrix.IsHermitian.eigenvalues (isHermitian_partialCorrMatrix hS) j| < 1)
    (u v : V) :
    Filter.Tendsto (fun k : ℕ ↦ (partialCorrMatrix S ^ k) u v) Filter.atTop (nhds 0) := by
  simp_rw [pow_partialCorrMatrix_apply hS u v]
  have hzero : (0 : ℝ) = ∑ _j : V, (0 : ℝ) := by simp
  rw [hzero]
  refine tendsto_finsetSum Finset.univ fun j _ ↦ ?_
  have hlim :
      Filter.Tendsto (fun k : ℕ ↦
          Matrix.IsHermitian.eigenvalues (isHermitian_partialCorrMatrix hS) j ^ k)
        Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (heig j)
  simpa only [mul_zero, zero_mul] using (tendsto_const_nhds.mul hlim).mul tendsto_const_nhds

/-- Neumann series expansion of the inflated correlation matrix: if all eigenvalues of
`R = partialCorrMatrix S` have absolute value strictly less than `1`, then
`∑_{k=0}^∞ (R ^ k)_{uv} = (Ω^V)_{uv}` entrywise. -/
theorem hasSum_pow_partialCorrMatrix_inflatedCorrMatrix {S : Matrix V V ℝ} (hS : S.PosDef)
    (heig : ∀ j : V, |Matrix.IsHermitian.eigenvalues (isHermitian_partialCorrMatrix hS) j| < 1)
    (u v : V) :
    HasSum (fun k : ℕ ↦ (partialCorrMatrix S ^ k) u v) (inflatedCorrMatrix S u v) := by
  let hR : (partialCorrMatrix S).IsHermitian := isHermitian_partialCorrMatrix hS
  let U : Matrix V V ℝ := (hR.eigenvectorUnitary : Matrix V V ℝ)
  have hinv_diag :
      diagonal (fun j ↦ 1 - hR.eigenvalues j) * diagonal (fun j ↦ (1 - hR.eigenvalues j)⁻¹) =
        1 := by
    rw [diagonal_mul_diagonal]
    ext a b
    by_cases hab : a = b
    · subst hab
      have hne : 1 - hR.eigenvalues a ≠ 0 := by linarith [(abs_lt.mp (heig a)).2]
      simp [mul_inv_cancel₀ hne]
    · simp [hab]
  have hinf : inflatedCorrMatrix S =
      Unitary.conjStarAlgAut ℝ (Matrix V V ℝ) hR.eigenvectorUnitary
        (diagonal (fun j ↦ (1 - hR.eigenvalues j)⁻¹)) := by
    rw [inflatedCorrMatrix_def]
    apply inv_eq_right_inv
    have h1R : 1 - partialCorrMatrix S =
        Unitary.conjStarAlgAut ℝ (Matrix V V ℝ) hR.eigenvectorUnitary
          (diagonal (fun j ↦ 1 - hR.eigenvalues j)) := by
      simpa using hR.one_sub_smul_eq_conjStarAlgAut_diagonal 1
    rw [h1R, ← map_mul, hinv_diag, map_one]
  have hinf_uv : inflatedCorrMatrix S u v =
      ∑ j : V, U u j * (1 - hR.eigenvalues j)⁻¹ * U v j := by
    rw [hinf, Unitary.conjStarAlgAut_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mul_diagonal]
    simp [U, star_apply]
  simp_rw [pow_partialCorrMatrix_apply hS u v]
  rw [hinf_uv]
  refine hasSum_finset_sum Finset.univ fun j _ ↦ ?_
  have hgeom : HasSum (fun k : ℕ ↦ hR.eigenvalues j ^ k) (1 - hR.eigenvalues j)⁻¹ :=
    hasSum_geometric_of_abs_lt_one (heig j)
  simpa only [mul_assoc] using ((hgeom.mul_left (U u j)).mul_right (U v j))

/-- Separation between `Ω_{[A|Aᶜ]} = corrMatrix (partialCov S A Aᶜ)` and
`Ω_{AA·Aᶜ} = partialCov (corrMatrix S) A Aᶜ`: on `Fin 2` with `S = [[1, 1/2], [1/2, 1]]` and
`A = {0}`, `Ω_{[A|Aᶜ]}` has diagonal entry `1` whereas `Ω_{AA·Aᶜ}` has diagonal entry `3 / 4`. -/
theorem exists_posDef_corrMatrix_partialCov_ne_partialCov_corrMatrix :
    ∃ (S : Matrix (Fin 2) (Fin 2) ℝ) (_ : S.PosDef) (A : Finset (Fin 2)),
      corrMatrix (partialCov S A Aᶜ) ≠
        partialCov (corrMatrix S) A Aᶜ := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then (1 : ℝ) else (1 / 2 : ℝ)
  have hS : S.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos (by ext i j; simp [S, eq_comm]) fun x hx ↦ ?_
    have hsum : star x ⬝ᵥ (S *ᵥ x) =
        (x 0 + (1 / 2 : ℝ) * x 1) ^ 2 + (3 / 4 : ℝ) * x 1 ^ 2 := by
      simp [S, dotProduct, mulVec, Fin.sum_univ_two]
      ring
    rw [hsum]
    by_contra hle
    have hx1 : x 1 = 0 := sq_eq_zero_iff.mp (by
      have h1 : (3 / 4 : ℝ) * x 1 ^ 2 ≤ 0 := by linarith [sq_nonneg (x 0 + (1 / 2 : ℝ) * x 1)]
      nlinarith)
    have hx0 : x 0 = 0 := sq_eq_zero_iff.mp (by
      have h2 : (x 0 + (1 / 2 : ℝ) * x 1) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (x 1)]
      rw [hx1, mul_zero, add_zero] at h2
      exact le_antisymm h2 (sq_nonneg _))
    exact hx (funext fun i ↦ by fin_cases i <;> simp [hx0, hx1])
  let A : Finset (Fin 2) := {0}
  let x0 : A := ⟨0, Finset.mem_singleton_self 0⟩
  have hcorr_diag : corrMatrix S = S := by
    ext i j
    rw [corrMatrix_apply_eq_div_sqrt hS]
    fin_cases i <;> fin_cases j <;> simp [S]
  have hlhs : corrMatrix (partialCov S A Aᶜ) x0 x0 = 1 :=
    corrMatrix_diag (posDef_partialCov hS disjoint_compl_right) x0
  have hAc_mem : ∀ z : (Aᶜ : Finset (Fin 2)), z.1 = 1 := fun ⟨z, hz⟩ ↦ by
    have hz0 : z ∉ A := Finset.mem_compl.mp hz
    fin_cases z
    · exact (hz0 (Finset.mem_singleton_self 0)).elim
    · rfl
  let _ : Unique (Aᶜ : Finset (Fin 2)) :=
    { default := ⟨1, Finset.mem_compl.mpr (by decide)⟩
      uniq := fun z ↦ Subtype.ext (hAc_mem z) }
  have hinv1 : (principalSubmatrix S Aᶜ)⁻¹ =
      Matrix.of (fun _ _ : (Aᶜ : Finset (Fin 2)) ↦ (1 : ℝ)) := by
    apply inv_eq_right_inv
    ext a b
    have ha : a.1 = 1 := hAc_mem a
    have hb : b = a := Subsingleton.elim b a
    have hd1 : (default : (Aᶜ : Finset (Fin 2))).1 = 1 := rfl
    subst hb
    simp [S, Matrix.mul_apply, principalSubmatrix_apply, ha, hd1]
  have hrhs : partialCov (corrMatrix S) A Aᶜ x0 x0 = 3 / 4 := by
    simp only [hcorr_diag, partialCov_apply, partialCovEntry_def, hinv1, dotProduct, mulVec,
      Fintype.sum_unique, x0, S, Matrix.of_apply]
    rw [hAc_mem default]
    norm_num
  refine ⟨S, hS, A, fun heq ↦ ?_⟩
  have hval := congrFun (congrFun heq x0) x0
  rw [hlhs, hrhs] at hval
  norm_num at hval

end Section4NeumannAndConditionalCorr

section ConcreteWitness

/-- A four-vertex non-tree concentration graph: leaf `0` attached to triangle `{1, 2, 3}`. -/
def sampleCycleGraph : SimpleGraph (Fin 4) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun v hv ↦ by fin_cases v <;> simp_all⟩

/-- Decidable adjacency instance for `sampleCycleGraph`. -/
scoped instance instDecidableRelSampleCycleGraphAdj :
    DecidableRel sampleCycleGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)))

/-- Positive-definite precision matrix adapted to `sampleCycleGraph` (`K 0 1 = 1 > 0` makes it
non-MTP₂ while signed MTP₂ holds via `δ = ![-1, 1, 1, 1]`). -/
noncomputable def sampleCyclePrecision : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if i = j then (if i = 0 then (2 : ℝ) else 4)
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1
    else if sampleCycleGraph.Adj i j then -1
    else 0

/-- Covariance matrix `sampleCycleCov = sampleCyclePrecision⁻¹` for the four-vertex witness. -/
noncomputable def sampleCycleCov : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if (i = 0 ∧ j = 0) then 10 / 17
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then -(3 / 17)
    else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then -(1 / 17)
    else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then -(1 / 17)
    else if (i = 1 ∧ j = 1) then 6 / 17
    else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 2 / 17
    else if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then 2 / 17
    else if (i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 3) then 26 / 85
    else 9 / 85

/-- The witness precision matrix `sampleCyclePrecision` is positive definite. -/
theorem sampleCyclePrecision_posDef : sampleCyclePrecision.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [sampleCyclePrecision, sampleCycleGraph]
  · have hsum : star x ⬝ᵥ (sampleCyclePrecision *ᵥ x) =
        (x 0 + x 1) ^ 2 + x 0 ^ 2 + (x 1 - x 2) ^ 2 + (x 1 - x 3) ^ 2 +
          (x 2 - x 3) ^ 2 + x 1 ^ 2 + 2 * x 2 ^ 2 + 2 * x 3 ^ 2 := by
      simp [sampleCyclePrecision, sampleCycleGraph, dotProduct, mulVec, Fin.sum_univ_four]
      ring
    rw [hsum]
    by_contra hle
    have hx0 : x 0 = 0 := sq_eq_zero_iff.mp (by
      have : x 0 ^ 2 ≤ 0 := by
        linarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1 - x 2), sq_nonneg (x 1 - x 3),
          sq_nonneg (x 2 - x 3), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
      exact le_antisymm this (sq_nonneg _))
    have hx1 : x 1 = 0 := sq_eq_zero_iff.mp (by
      have : x 1 ^ 2 ≤ 0 := by
        linarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1 - x 2),
          sq_nonneg (x 1 - x 3), sq_nonneg (x 2 - x 3), sq_nonneg (x 2), sq_nonneg (x 3)]
      exact le_antisymm this (sq_nonneg _))
    have hx2 : x 2 = 0 := sq_eq_zero_iff.mp (by
      have : 2 * x 2 ^ 2 ≤ 0 := by
        linarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1 - x 2),
          sq_nonneg (x 1 - x 3), sq_nonneg (x 2 - x 3), sq_nonneg (x 1), sq_nonneg (x 3)]
      nlinarith [sq_nonneg (x 2)])
    have hx3 : x 3 = 0 := sq_eq_zero_iff.mp (by
      have : 2 * x 3 ^ 2 ≤ 0 := by
        linarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1 - x 2),
          sq_nonneg (x 1 - x 3), sq_nonneg (x 2 - x 3), sq_nonneg (x 1), sq_nonneg (x 2)]
      nlinarith [sq_nonneg (x 3)])
    exact hx (funext fun i ↦ by fin_cases i <;> simp [hx0, hx1, hx2, hx3])

/-- Explicit inverse verification `sampleCycleCov⁻¹ = sampleCyclePrecision`. -/
theorem sampleCycleCov_inv : sampleCycleCov⁻¹ = sampleCyclePrecision := by
  apply inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sampleCycleCov, sampleCyclePrecision, sampleCycleGraph, Matrix.mul_apply,
      Fin.sum_univ_four] <;>
    norm_num

/-- The witness covariance matrix `sampleCycleCov` is positive definite. -/
theorem sampleCycleCov_posDef : sampleCycleCov.PosDef := by
  have h := sampleCyclePrecision_posDef.inv
  have hinv : sampleCyclePrecision⁻¹ = sampleCycleCov := by
    let : Invertible sampleCycleCov := by
      refine invertibleOfLeftInverse _ sampleCyclePrecision ?_
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [sampleCycleCov, sampleCyclePrecision, sampleCycleGraph, Matrix.mul_apply,
          Fin.sum_univ_four] <;>
        norm_num
    rw [← sampleCycleCov_inv, Matrix.inv_inv_of_invertible]
  exact hinv ▸ h

/-- The concentration matrix `sampleCycleCov⁻¹` is adapted to `sampleCycleGraph`. -/
theorem sampleCyclePrecision_isAdaptedTo :
    IsAdaptedTo sampleCycleCov⁻¹ sampleCycleGraph := by
  rw [sampleCycleCov_inv, isAdaptedTo_def]
  intro u v huv hne
  fin_cases u <;> fin_cases v <;>
    simp_all [sampleCyclePrecision, sampleCycleGraph]

/-- `sampleCycleGraph` is not a tree (because `{1, 2, 3}` forms a cycle). -/
theorem not_sampleCycleGraph_isTree : ¬ sampleCycleGraph.IsTree := by
  intro hTree
  have h12 : sampleCycleGraph.Adj 1 2 := by simp [sampleCycleGraph]
  have h13 : sampleCycleGraph.Adj 1 3 := by simp [sampleCycleGraph]
  have h32 : sampleCycleGraph.Adj 3 2 := by simp [sampleCycleGraph]
  let p1 : sampleCycleGraph.Path 1 2 := ⟨h12.toWalk, h12.isPath_toWalk⟩
  let p2 : sampleCycleGraph.Path 1 2 :=
    ⟨SimpleGraph.Walk.cons h13 h32.toWalk, by
      rw [SimpleGraph.Walk.isPath_def]
      simp [SimpleGraph.Walk.support_cons]⟩
  have heq := (hTree.existsUnique_path 1 2).unique p1.2 p2.2
  have hlen := congrArg SimpleGraph.Walk.length heq
  simp [p1, p2] at hlen

/-- `sampleCycleCov` is not Gaussian MTP₂ because `sampleCycleCov⁻¹ 0 1 = 1 > 0`. -/
theorem sampleCycleGraph_not_mtp2 :
    ¬ (∀ u v : Fin 4, u ≠ v → sampleCycleCov⁻¹ u v ≤ 0) := by
  intro h
  have h01 := h 0 1 (by decide)
  rw [sampleCycleCov_inv] at h01
  simp [sampleCyclePrecision] at h01
  norm_num at h01

/-- `sampleCycleCov` is signed MTP₂ via the sign flip `δ = ![-1, 1, 1, 1]`. -/
theorem sampleCycleCov_signed_mtp2 :
    ∃ δ : Fin 4 → ℝ, (∀ u, δ u = 1 ∨ δ u = -1) ∧
      ∀ u w, u ≠ w → (diagonal δ * sampleCycleCov⁻¹ * diagonal δ) u w ≤ 0 := by
  refine ⟨fun u ↦ if u = 0 then -1 else 1, fun u ↦ by fin_cases u <;> simp, fun u w huw ↦ ?_⟩
  rw [sampleCycleCov_inv, Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases u <;> fin_cases w <;>
    simp_all [sampleCyclePrecision, sampleCycleGraph]

/-- `sampleCycleGraph` admits both a chordless path (`0 → 1 → 2`) and a non-chordless path
(`1 → 3 → 2`). -/
theorem sampleCycleGraph_chordless_path_and_non_chordless_path :
    (∃ p : sampleCycleGraph.Path 0 2, p.1.IsChordless) ∧
      (∃ q : sampleCycleGraph.Path 1 2, ¬ q.1.IsChordless) := by
  have h01 : sampleCycleGraph.Adj 0 1 := by simp [sampleCycleGraph]
  have h12 : sampleCycleGraph.Adj 1 2 := by simp [sampleCycleGraph]
  have h13 : sampleCycleGraph.Adj 1 3 := by simp [sampleCycleGraph]
  have h32 : sampleCycleGraph.Adj 3 2 := by simp [sampleCycleGraph]
  refine ⟨⟨⟨SimpleGraph.Walk.cons h01 h12.toWalk, by
      rw [SimpleGraph.Walk.isPath_def]
      simp [SimpleGraph.Walk.support_cons]⟩, ?_⟩,
    ⟨⟨SimpleGraph.Walk.cons h13 h32.toWalk, by
      rw [SimpleGraph.Walk.isPath_def]
      simp [SimpleGraph.Walk.support_cons]⟩, ?_⟩⟩
  · have hsupp : (SimpleGraph.Walk.cons h01 h12.toWalk).support = [0, 1, 2] := by
      simp [SimpleGraph.Walk.support_cons, SimpleGraph.Adj.toWalk]
    have hedges : (SimpleGraph.Walk.cons h01 h12.toWalk).edges = [s(0, 1), s(1, 2)] := by
      simp [SimpleGraph.Walk.edges_cons, SimpleGraph.Adj.toWalk]
    rw [SimpleGraph.Walk.isChordless_iff_forall_mem_edges]
    intro u v hu hv hadj
    rw [hsupp] at hu hv
    rw [hedges]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      first | (exfalso; simp [sampleCycleGraph] at hadj; done) | decide
  · intro hc
    have hmem1 : (1 : Fin 4) ∈ (SimpleGraph.Walk.cons h13 h32.toWalk).support := by simp
    have hmem2 : (2 : Fin 4) ∈ (SimpleGraph.Walk.cons h13 h32.toWalk).support := by simp
    have hedge := hc.mem_edges hmem1 hmem2 h12
    simp at hedge

private lemma sampleCycleGraph_adj_zero_iff (v : Fin 4) :
    sampleCycleGraph.Adj 0 v ↔ v = 1 := by
  fin_cases v <;> simp [sampleCycleGraph]

private lemma not_zero_mem_path_of_ne {x y : Fin 4} (hx : x ≠ 0) (hy : y ≠ 0)
    (p : sampleCycleGraph.Path x y) : (0 : Fin 4) ∉ vertexFinset p.1 := by
  intro hmem
  rw [mem_vertexFinset] at hmem
  obtain ⟨k, hk_eq, hk_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hmem
  have hk_pos : 0 < k := by
    by_contra hk0
    have : k = 0 := by omega
    subst this
    rw [SimpleGraph.Walk.getVert_zero] at hk_eq
    exact hx hk_eq
  have hk_lt : k < p.1.length := by
    by_contra hge
    have : k = p.1.length := by omega
    subst this
    rw [SimpleGraph.Walk.getVert_length] at hk_eq
    exact hy hk_eq
  have hadj_prev : sampleCycleGraph.Adj 0 (p.1.getVert (k - 1)) := by
    rw [← hk_eq]
    have h := p.1.adj_getVert_succ (i := k - 1) (by omega)
    rw [Nat.sub_add_cancel hk_pos] at h
    exact h.symm
  have hadj_next : sampleCycleGraph.Adj 0 (p.1.getVert (k + 1)) := by
    rw [← hk_eq]
    exact p.1.adj_getVert_succ hk_lt
  have h1 : p.1.getVert (k - 1) = 1 := (sampleCycleGraph_adj_zero_iff _).mp hadj_prev
  have h2 : p.1.getVert (k + 1) = 1 := (sampleCycleGraph_adj_zero_iff _).mp hadj_next
  have hinj := p.2.getVert_injOn (show k - 1 ≤ p.1.length by omega)
    (show k + 1 ≤ p.1.length by omega) (h1.trans h2.symm)
  omega

private lemma one_mem_path_from_zero {y : Fin 4} (hy : y ≠ 0)
    (p : sampleCycleGraph.Path 0 y) : (1 : Fin 4) ∈ vertexFinset p.1 := by
  rcases p with ⟨w, hw⟩
  cases w with
  | nil => exact (hy rfl).elim
  | @cons _ z _ h0z q =>
    have hz1 : z = 1 := (sampleCycleGraph_adj_zero_iff z).mp h0z
    subst hz1
    simp [mem_vertexFinset]

private lemma sampleCycleCov_pathWeight_signed_pos {x y : Fin 4}
    (p : sampleCycleGraph.Path x y) :
    0 < |pathWeight sampleCycleCov p.1| := by
  have hadj_ne0 : ∀ u v : Fin 4, sampleCycleGraph.Adj u v → sampleCycleCov⁻¹ u v ≠ 0 := by
    intro u v huv
    rw [sampleCycleCov_inv]
    fin_cases u <;> fin_cases v <;> simp_all [sampleCyclePrecision, sampleCycleGraph]
  have hwalk_ne0 : ∀ {u v : Fin 4} (w : sampleCycleGraph.Walk u v),
      edgeProd sampleCycleCov⁻¹ w ≠ 0 := by
    intro u v w
    induction w with
    | nil => simp
    | cons huv q ih =>
      rw [edgeProd_cons]
      exact mul_ne_zero (hadj_ne0 _ _ huv) ih
  have hw_ne0 : pathWeight sampleCycleCov p.1 ≠ 0 := by
    rw [pathWeight_eq_det_principalSubmatrix sampleCycleCov_posDef]
    exact mul_ne_zero
      (mul_ne_zero (pow_ne_zero _ (by norm_num))
        (det_principalSubmatrix_pos sampleCycleCov_posDef (vertexFinset p.1)).ne')
      (hwalk_ne0 p.1)
  exact abs_pos.mpr hw_ne0

private lemma pairPathBetweenness_sampleCycle_zero_right (x y : Fin 4)
    (hx : x ≠ 0) (hy : y ≠ 0) :
    pairPathBetweenness (inflatedCorrMatrix sampleCycleCov) sampleCycleGraph x y 0 = 0 := by
  rw [pairPathBetweenness_inflatedCorrMatrix sampleCycleCov_posDef, pairPathBetweenness_def]
  have hnum : (∑ p : sampleCycleGraph.Path x y,
      if (0 : Fin 4) ∈ vertexFinset p.1 then |pathWeight sampleCycleCov p.1| else 0) = 0 := by
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    simp [not_zero_mem_path_of_ne hx hy p]
  rw [hnum, zero_div]

private lemma pairPathBetweenness_sampleCycle_zero_to_one_left (y : Fin 4) (hy : y ≠ 0)
    (hp : Nonempty (sampleCycleGraph.Path 0 y)) :
    pairPathBetweenness (inflatedCorrMatrix sampleCycleCov) sampleCycleGraph 0 y 1 = 1 := by
  rw [pairPathBetweenness_inflatedCorrMatrix sampleCycleCov_posDef, pairPathBetweenness_def]
  have hnum : (∑ p : sampleCycleGraph.Path 0 y,
      if (1 : Fin 4) ∈ vertexFinset p.1 then |pathWeight sampleCycleCov p.1| else 0) =
      ∑ p : sampleCycleGraph.Path 0 y, |pathWeight sampleCycleCov p.1| :=
    Finset.sum_congr rfl fun p _ ↦ by simp [one_mem_path_from_zero hy p]
  obtain ⟨p₀⟩ := hp
  have hden_pos : 0 < ∑ p : sampleCycleGraph.Path 0 y, |pathWeight sampleCycleCov p.1| :=
    Finset.sum_pos' (fun p _ ↦ abs_nonneg _) ⟨p₀, Finset.mem_univ p₀,
      sampleCycleCov_pathWeight_signed_pos p₀⟩
  rw [hnum, div_self hden_pos.ne']

private lemma sampleCycleCov_vertexBetweenness_zero :
    vertexBetweenness (inflatedCorrMatrix sampleCycleCov) sampleCycleGraph 0 = 0 := by
  rw [vertexBetweenness_def]
  have hsum : (∑ x ∈ Finset.univ.erase (0 : Fin 4),
      ∑ y ∈ Finset.univ.erase (0 : Fin 4),
        pairPathBetweenness (inflatedCorrMatrix sampleCycleCov) sampleCycleGraph x y 0) =
      0 := by
    refine Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun y hy ↦ ?_
    exact pairPathBetweenness_sampleCycle_zero_right x y
      (Finset.ne_of_mem_erase hx) (Finset.ne_of_mem_erase hy)
  rw [hsum, mul_zero]

private lemma sampleCycleCov_vertexBetweenness_one_gt_two :
    2 < vertexBetweenness (inflatedCorrMatrix sampleCycleCov) sampleCycleGraph 1 := by
  let W := inflatedCorrMatrix sampleCycleCov
  have h01 : sampleCycleGraph.Adj 0 1 := by simp [sampleCycleGraph]
  have h12 : sampleCycleGraph.Adj 1 2 := by simp [sampleCycleGraph]
  have h13 : sampleCycleGraph.Adj 1 3 := by simp [sampleCycleGraph]
  let p02 : sampleCycleGraph.Path 0 2 :=
    ⟨SimpleGraph.Walk.cons h01 h12.toWalk, by
      rw [SimpleGraph.Walk.isPath_def]
      simp [SimpleGraph.Walk.support_cons]⟩
  let p03 : sampleCycleGraph.Path 0 3 :=
    ⟨SimpleGraph.Walk.cons h01 h13.toWalk, by
      rw [SimpleGraph.Walk.isPath_def]
      simp [SimpleGraph.Walk.support_cons]⟩
  let p213 : sampleCycleGraph.Path 2 3 :=
    ⟨SimpleGraph.Walk.cons h12.symm h13.toWalk, by
      rw [SimpleGraph.Walk.isPath_def]
      simp [SimpleGraph.Walk.support_cons]⟩
  have hB_02_1 : pairPathBetweenness W sampleCycleGraph 0 2 1 = 1 :=
    pairPathBetweenness_sampleCycle_zero_to_one_left 2 (by decide) ⟨p02⟩
  have hB_03_1 : pairPathBetweenness W sampleCycleGraph 0 3 1 = 1 :=
    pairPathBetweenness_sampleCycle_zero_to_one_left 3 (by decide) ⟨p03⟩
  have hB_23_1 : 0 < pairPathBetweenness W sampleCycleGraph 2 3 1 := by
    rw [pairPathBetweenness_inflatedCorrMatrix sampleCycleCov_posDef, pairPathBetweenness_def]
    have h1_in : (1 : Fin 4) ∈ vertexFinset p213.1 := by
      simp [p213, mem_vertexFinset]
    have hnum_pos : 0 < ∑ p : sampleCycleGraph.Path 2 3,
        if (1 : Fin 4) ∈ vertexFinset p.1 then |pathWeight sampleCycleCov p.1| else 0 := by
      refine Finset.sum_pos' (fun p _ ↦ by split_ifs <;> positivity) ⟨p213, Finset.mem_univ _, ?_⟩
      simp [h1_in, sampleCycleCov_pathWeight_signed_pos p213]
    have hden_pos : 0 < ∑ p : sampleCycleGraph.Path 2 3, |pathWeight sampleCycleCov p.1| :=
      Finset.sum_pos' (fun p _ ↦ abs_nonneg _)
        ⟨p213, Finset.mem_univ _, sampleCycleCov_pathWeight_signed_pos p213⟩
    exact div_pos hnum_pos hden_pos
  rw [vertexBetweenness_def]
  have hsym : ∀ x y, pairPathBetweenness W sampleCycleGraph x y 1 =
      pairPathBetweenness W sampleCycleGraph y x 1 := fun x y ↦ by
    rw [pairPathBetweenness_inflatedCorrMatrix sampleCycleCov_posDef,
      pairPathBetweenness_inflatedCorrMatrix sampleCycleCov_posDef]
    exact pairPathBetweenness_symm sampleCycleCov_posDef sampleCycleGraph x y 1
  have huniv : Finset.univ.erase (1 : Fin 4) = {0, 2, 3} := by decide
  rw [huniv]
  simp only [Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
    Finset.sum_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))),
    Finset.sum_singleton]
  have h00 := pairPathBetweenness_self_diag W sampleCycleGraph (by decide : (0 : Fin 4) ≠ 1)
  have h22 := pairPathBetweenness_self_diag W sampleCycleGraph (by decide : (2 : Fin 4) ≠ 1)
  have h33 := pairPathBetweenness_self_diag W sampleCycleGraph (by decide : (3 : Fin 4) ≠ 1)
  rw [h00, h22, h33, hsym 2 0, hsym 3 0, hsym 3 2, hB_02_1, hB_03_1]
  linarith

private lemma sampleCycleCov_vertexBetweenness_two_bounds :
    0 < vertexBetweenness (inflatedCorrMatrix sampleCycleCov) sampleCycleGraph 2 ∧
      vertexBetweenness (inflatedCorrMatrix sampleCycleCov) sampleCycleGraph 2 < 2 := by
  let W := inflatedCorrMatrix sampleCycleCov
  have h01 : sampleCycleGraph.Adj 0 1 := by simp [sampleCycleGraph]
  have h12 : sampleCycleGraph.Adj 1 2 := by simp [sampleCycleGraph]
  have h13 : sampleCycleGraph.Adj 1 3 := by simp [sampleCycleGraph]
  have h23 : sampleCycleGraph.Adj 2 3 := by simp [sampleCycleGraph]
  let p03 : sampleCycleGraph.Path 0 3 :=
    ⟨SimpleGraph.Walk.cons h01 h13.toWalk, by
      rw [SimpleGraph.Walk.isPath_def]
      simp [SimpleGraph.Walk.support_cons]⟩
  let p0123 : sampleCycleGraph.Path 0 3 :=
    ⟨SimpleGraph.Walk.cons h01 (SimpleGraph.Walk.cons h12 h23.toWalk), by
      rw [SimpleGraph.Walk.isPath_def]
      simp [SimpleGraph.Walk.support_cons]⟩
  have hB_01_2 : pairPathBetweenness W sampleCycleGraph 0 1 2 = 0 := by
    rw [pairPathBetweenness_inflatedCorrMatrix sampleCycleCov_posDef, pairPathBetweenness_def]
    have h2not : ∀ p : sampleCycleGraph.Path 0 1, (2 : Fin 4) ∉ vertexFinset p.1 := by
      intro p
      rcases p with ⟨w, hw⟩
      cases w with
      | @cons _ z _ h0z q =>
        have hz1 : z = 1 := (sampleCycleGraph_adj_zero_iff z).mp h0z
        subst hz1
        have hnil : q = SimpleGraph.Walk.nil :=
          (SimpleGraph.Walk.isPath_iff_nil.mp hw.of_cons).eq_nil
        subst hnil
        simp [mem_vertexFinset]
    have hnum : (∑ p : sampleCycleGraph.Path 0 1,
        if (2 : Fin 4) ∈ vertexFinset p.1 then |pathWeight sampleCycleCov p.1| else 0) = 0 :=
      Finset.sum_eq_zero fun p _ ↦ by simp [h2not p]
    rw [hnum, zero_div]
  have hB_03_2_pos : 0 < pairPathBetweenness W sampleCycleGraph 0 3 2 := by
    rw [pairPathBetweenness_inflatedCorrMatrix sampleCycleCov_posDef, pairPathBetweenness_def]
    have h2in : (2 : Fin 4) ∈ vertexFinset p0123.1 := by
      simp [p0123, mem_vertexFinset]
    have hnum_pos : 0 < ∑ p : sampleCycleGraph.Path 0 3,
        if (2 : Fin 4) ∈ vertexFinset p.1 then |pathWeight sampleCycleCov p.1| else 0 := by
      refine Finset.sum_pos' (fun p _ ↦ by split_ifs <;> positivity) ⟨p0123, Finset.mem_univ _, ?_⟩
      simp [h2in, sampleCycleCov_pathWeight_signed_pos p0123]
    have hden_pos : 0 < ∑ p : sampleCycleGraph.Path 0 3, |pathWeight sampleCycleCov p.1| :=
      Finset.sum_pos' (fun p _ ↦ abs_nonneg _)
        ⟨p0123, Finset.mem_univ _, sampleCycleCov_pathWeight_signed_pos p0123⟩
    exact div_pos hnum_pos hden_pos
  have hB2_eq : vertexBetweenness W sampleCycleGraph 2 =
      pairPathBetweenness W sampleCycleGraph 0 3 2 +
        pairPathBetweenness W sampleCycleGraph 1 3 2 := by
    rw [vertexBetweenness_def]
    have hsym : ∀ x y, pairPathBetweenness W sampleCycleGraph x y 2 =
        pairPathBetweenness W sampleCycleGraph y x 2 := fun x y ↦ by
      rw [pairPathBetweenness_inflatedCorrMatrix sampleCycleCov_posDef,
        pairPathBetweenness_inflatedCorrMatrix sampleCycleCov_posDef]
      exact pairPathBetweenness_symm sampleCycleCov_posDef sampleCycleGraph x y 2
    have huniv : Finset.univ.erase (2 : Fin 4) = {0, 1, 3} := by decide
    rw [huniv]
    simp only [Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({1, 3} : Finset (Fin 4))),
      Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({3} : Finset (Fin 4))),
      Finset.sum_singleton]
    have h00 := pairPathBetweenness_self_diag W sampleCycleGraph (by decide : (0 : Fin 4) ≠ 2)
    have h11 := pairPathBetweenness_self_diag W sampleCycleGraph (by decide : (1 : Fin 4) ≠ 2)
    have h33 := pairPathBetweenness_self_diag W sampleCycleGraph (by decide : (3 : Fin 4) ≠ 2)
    rw [h00, h11, h33, hsym 1 0, hsym 3 0, hsym 3 1, hB_01_2]
    ring
  have hB2_pos : 0 < vertexBetweenness W sampleCycleGraph 2 := by
    rw [hB2_eq]
    exact add_pos_of_pos_of_nonneg hB_03_2_pos (pairPathBetweenness_nonneg W sampleCycleGraph 1 3 2)
  have hB2_lt2 : vertexBetweenness W sampleCycleGraph 2 < 2 := by
    rw [hB2_eq]
    have hB_03_2_lt : pairPathBetweenness W sampleCycleGraph 0 3 2 < 1 := by
      rw [pairPathBetweenness_inflatedCorrMatrix sampleCycleCov_posDef, pairPathBetweenness_def]
      have h2not : (2 : Fin 4) ∉ vertexFinset p03.1 := by
        simp [p03, mem_vertexFinset]
      have hnum_lt :
          (∑ p : sampleCycleGraph.Path 0 3,
            if (2 : Fin 4) ∈ vertexFinset p.1 then |pathWeight sampleCycleCov p.1| else 0) <
          ∑ p : sampleCycleGraph.Path 0 3, |pathWeight sampleCycleCov p.1| := by
        refine Finset.sum_lt_sum (fun p _ ↦ by split_ifs <;> [exact le_rfl; exact abs_nonneg _])
          ⟨p03, Finset.mem_univ _, ?_⟩
        simp [h2not, sampleCycleCov_pathWeight_signed_pos p03]
      have hden_pos : 0 < ∑ p : sampleCycleGraph.Path 0 3, |pathWeight sampleCycleCov p.1| :=
        Finset.sum_pos' (fun p _ ↦ abs_nonneg _)
          ⟨p03, Finset.mem_univ _, sampleCycleCov_pathWeight_signed_pos p03⟩
      exact (div_lt_one hden_pos).mpr hnum_lt
    have hB_13_2_le : pairPathBetweenness W sampleCycleGraph 1 3 2 ≤ 1 :=
      pairPathBetweenness_le_one W sampleCycleGraph 1 3 2
    linarith
  exact ⟨hB2_pos, hB2_lt2⟩

private lemma sampleCycleCov_pairPathBetweenness_swap23 (x y : Fin 4) :
    pairPathBetweenness sampleCycleCov sampleCycleGraph (Equiv.swap 2 3 x) (Equiv.swap 2 3 y) 3 =
      pairPathBetweenness sampleCycleCov sampleCycleGraph x y 2 := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 2 3
  have hσ_adj : ∀ u v, sampleCycleGraph.Adj (σ u) (σ v) ↔ sampleCycleGraph.Adj u v := by
    intro u v
    fin_cases u <;> fin_cases v <;> simp [σ, Equiv.swap_apply_def, sampleCycleGraph]
  let eG : sampleCycleGraph ≃g sampleCycleGraph :=
    { toEquiv := σ, map_rel_iff' := hσ_adj _ _ }
  have hKσ : ∀ u v, sampleCyclePrecision (σ u) (σ v) = sampleCyclePrecision u v := by
    intro u v
    fin_cases u <;> fin_cases v <;>
      simp [σ, Equiv.swap_apply_def, sampleCyclePrecision, sampleCycleGraph]
  have hSσ : ∀ u v, sampleCycleCov (σ u) (σ v) = sampleCycleCov u v := by
    intro u v
    fin_cases u <;> fin_cases v <;> simp [σ, Equiv.swap_apply_def, sampleCycleCov]
  have heG_symm : ∀ z, eG.symm.toHom (eG.toHom z) = z := fun z ↦ σ.symm_apply_apply z
  have heG_appl : ∀ z, eG.toHom (eG.symm.toHom z) = z := fun z ↦ σ.apply_symm_apply z
  let pEquiv : sampleCycleGraph.Path x y ≃ sampleCycleGraph.Path (σ x) (σ y) :=
    { toFun := fun p ↦ ⟨p.1.map eG.toHom, p.2.map eG.injective⟩
      invFun := fun q ↦
        ⟨(q.1.map eG.symm.toHom).copy (heG_symm x) (heG_symm y),
          (SimpleGraph.Walk.isPath_copy _ _ _).mpr (q.2.map eG.symm.injective)⟩
      left_inv := fun p ↦ Subtype.ext <| SimpleGraph.Walk.ext_getVert_le_length
        (by
          dsimp only
          rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_map,
            SimpleGraph.Walk.length_map])
        fun k _ ↦ by
          dsimp only
          rw [SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.getVert_map,
            SimpleGraph.Walk.getVert_map]
          exact heG_symm _
      right_inv := fun q ↦ Subtype.ext <| SimpleGraph.Walk.ext_getVert_le_length
        (by
          dsimp only
          rw [SimpleGraph.Walk.length_map, SimpleGraph.Walk.length_copy,
            SimpleGraph.Walk.length_map])
        fun k _ ↦ by
          dsimp only
          rw [SimpleGraph.Walk.getVert_map, SimpleGraph.Walk.getVert_copy,
            SimpleGraph.Walk.getVert_map]
          exact heG_appl _ }
  have hpw : ∀ p : sampleCycleGraph.Path x y,
      pathWeight sampleCycleCov (pEquiv p).1 = pathWeight sampleCycleCov p.1 := by
    intro p
    rw [pathWeight_eq_det_principalSubmatrix sampleCycleCov_posDef,
      pathWeight_eq_det_principalSubmatrix sampleCycleCov_posDef]
    have hverts : vertexFinset (pEquiv p).1 = (vertexFinset p.1).image σ := by
      ext v
      change v ∈ vertexFinset (p.1.map eG.toHom) ↔ v ∈ (vertexFinset p.1).image σ
      rw [mem_vertexFinset, SimpleGraph.Walk.support_map, List.mem_map,
        Finset.mem_image]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨a, mem_vertexFinset.mpr ha, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨a, mem_vertexFinset.mp ha, rfl⟩
    have hcard : (vertexFinset (pEquiv p).1).card = (vertexFinset p.1).card := by
      rw [hverts, Finset.card_image_of_injective _ σ.injective]
    have hdet :
        (principalSubmatrix sampleCycleCov (vertexFinset (pEquiv p).1)).det =
          (principalSubmatrix sampleCycleCov (vertexFinset p.1)).det := by
      let eV : (vertexFinset p.1) ≃ (vertexFinset (pEquiv p).1) :=
        { toFun := fun a ↦ ⟨σ a.1, by rw [hverts]; exact Finset.mem_image_of_mem _ a.2⟩
          invFun := fun b ↦ ⟨σ.symm b.1, by
            have hb : b.1 ∈ (vertexFinset p.1).image σ := hverts ▸ b.2
            obtain ⟨a, ha, hab⟩ := Finset.mem_image.mp hb
            have ha_eq : σ.symm b.1 = a := σ.symm_apply_eq.mpr hab.symm
            rwa [ha_eq]⟩
          left_inv := fun a ↦ Subtype.ext (σ.symm_apply_apply a.1)
          right_inv := fun b ↦ Subtype.ext (σ.apply_symm_apply b.1) }
      have hsub :
          (principalSubmatrix sampleCycleCov (vertexFinset (pEquiv p).1)).submatrix
              eV eV =
            principalSubmatrix sampleCycleCov (vertexFinset p.1) := by
        ext a b
        simp [principalSubmatrix_apply, eV, hSσ]
      rw [← hsub, det_submatrix_equiv_self]
    have hedge : edgeProd sampleCycleCov⁻¹ (pEquiv p).1 = edgeProd sampleCycleCov⁻¹ p.1 := by
      change edgeProd sampleCycleCov⁻¹ (p.1.map eG.toHom) = edgeProd sampleCycleCov⁻¹ p.1
      rw [edgeProd_map, sampleCycleCov_inv]
      have hKeG : ∀ u v, sampleCyclePrecision (eG.toHom u) (eG.toHom v) =
          sampleCyclePrecision u v := hKσ
      have hwalk_eq : ∀ {u v : Fin 4} (w : sampleCycleGraph.Walk u v),
          edgeProd (sampleCyclePrecision.submatrix eG.toHom eG.toHom) w =
            edgeProd sampleCyclePrecision w := by
        intro u v w
        induction w with
        | nil => simp
        | cons huv q ih =>
          simp only [edgeProd_cons, Matrix.submatrix_apply]
          rw [ih, hKeG]
      exact hwalk_eq p.1
    rw [hcard, hdet, hedge]
  have hmem3 : ∀ p : sampleCycleGraph.Path x y,
      (3 : Fin 4) ∈ vertexFinset (pEquiv p).1 ↔ (2 : Fin 4) ∈ vertexFinset p.1 := by
    intro p
    change (3 : Fin 4) ∈ vertexFinset (p.1.map eG.toHom) ↔ (2 : Fin 4) ∈ vertexFinset p.1
    rw [mem_vertexFinset, SimpleGraph.Walk.support_map, List.mem_map,
      mem_vertexFinset]
    constructor
    · rintro ⟨a, ha, ha3⟩
      have hσ2 : (eG : Fin 4 → Fin 4) 2 = 3 := by simp [eG, σ]
      rw [← hσ2] at ha3
      exact (eG.injective ha3) ▸ ha
    · intro h2
      exact ⟨2, h2, by simp [eG, σ]⟩
  rw [pairPathBetweenness_def, pairPathBetweenness_def]
  congr 1
  · refine (Fintype.sum_equiv pEquiv
      (fun p ↦ if (2 : Fin 4) ∈ vertexFinset p.1 then |pathWeight sampleCycleCov p.1| else 0)
      (fun q ↦ if (3 : Fin 4) ∈ vertexFinset q.1 then |pathWeight sampleCycleCov q.1| else 0)
      fun p ↦ ?_).symm
    simp only [hpw p, hmem3 p]
  · refine (Fintype.sum_equiv pEquiv
      (fun p ↦ |pathWeight sampleCycleCov p.1|)
      (fun q ↦ |pathWeight sampleCycleCov q.1|) fun p ↦ ?_).symm
    rw [hpw p]

private lemma sampleCycleCov_vertexBetweenness_three_eq_two :
    vertexBetweenness (inflatedCorrMatrix sampleCycleCov) sampleCycleGraph 3 =
      vertexBetweenness (inflatedCorrMatrix sampleCycleCov) sampleCycleGraph 2 := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 2 3
  rw [vertexBetweenness_inflatedCorrMatrix sampleCycleCov_posDef,
    vertexBetweenness_inflatedCorrMatrix sampleCycleCov_posDef, vertexBetweenness_def,
    vertexBetweenness_def]
  congr 1
  have hperm_erase : Finset.univ.erase (3 : Fin 4) =
      (Finset.univ.erase (2 : Fin 4)).map σ.toEmbedding := by
    ext v
    simp [σ]
  rw [hperm_erase, Finset.sum_map]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  exact sampleCycleCov_pairPathBetweenness_swap23 x y

/-- Joint non-vacuity and nontrivial betweenness ranking for `sampleCycleCov` on `sampleCycleGraph`:
`B(0) = 0 < B(2) < B(1)` and normalized betweenness satisfies
`B̃(0) = 0 < B̃(2) < B̃(1) = 1`. -/
theorem sampleCycleCov_betweenness_order :
    let W := inflatedCorrMatrix sampleCycleCov
    vertexBetweenness W sampleCycleGraph 0 = 0 ∧
      0 < vertexBetweenness W sampleCycleGraph 2 ∧
      vertexBetweenness W sampleCycleGraph 2 < vertexBetweenness W sampleCycleGraph 1 ∧
      normalizedBetweenness W sampleCycleGraph 0 = 0 ∧
      0 < normalizedBetweenness W sampleCycleGraph 2 ∧
      normalizedBetweenness W sampleCycleGraph 2 < 1 ∧
      normalizedBetweenness W sampleCycleGraph 1 = 1 := by
  intro W
  have hB0 : vertexBetweenness W sampleCycleGraph 0 = 0 :=
    sampleCycleCov_vertexBetweenness_zero
  obtain ⟨hB2_pos, hB2_lt2⟩ := sampleCycleCov_vertexBetweenness_two_bounds
  have hB1_gt2 : 2 < vertexBetweenness W sampleCycleGraph 1 :=
    sampleCycleCov_vertexBetweenness_one_gt_two
  have hB2_lt_B1 :
      vertexBetweenness W sampleCycleGraph 2 < vertexBetweenness W sampleCycleGraph 1 :=
    hB2_lt2.trans hB1_gt2
  have hB3_eq :
      vertexBetweenness W sampleCycleGraph 3 = vertexBetweenness W sampleCycleGraph 2 :=
    sampleCycleCov_vertexBetweenness_three_eq_two
  have hmin_all : ∀ u : Fin 4, vertexBetweenness W sampleCycleGraph 0 ≤
      vertexBetweenness W sampleCycleGraph u := fun u ↦ by
    rw [hB0]
    exact vertexBetweenness_nonneg W sampleCycleGraph u
  have hmax_all : ∀ u : Fin 4, vertexBetweenness W sampleCycleGraph u ≤
      vertexBetweenness W sampleCycleGraph 1 := fun u ↦ by
    fin_cases u <;> dsimp
    · rw [hB0]; exact (hB2_pos.trans hB2_lt_B1).le
    · exact le_rfl
    · exact hB2_lt_B1.le
    · rw [hB3_eq]; exact hB2_lt_B1.le
  have hinf_eq : Finset.univ.inf' Finset.univ_nonempty (vertexBetweenness W sampleCycleGraph) = 0 :=
    le_antisymm (hB0 ▸ Finset.inf'_le (vertexBetweenness W sampleCycleGraph) (Finset.mem_univ 0))
      (Finset.le_inf' _ _ fun u _ ↦ vertexBetweenness_nonneg W sampleCycleGraph u)
  have hsup_eq : Finset.univ.sup' Finset.univ_nonempty (vertexBetweenness W sampleCycleGraph) =
      vertexBetweenness W sampleCycleGraph 1 :=
    le_antisymm (Finset.sup'_le _ _ fun u _ ↦ hmax_all u)
      (Finset.le_sup' (vertexBetweenness W sampleCycleGraph) (Finset.mem_univ 1))
  have hspan : Finset.univ.inf' Finset.univ_nonempty (vertexBetweenness W sampleCycleGraph) <
      Finset.univ.sup' Finset.univ_nonempty (vertexBetweenness W sampleCycleGraph) := by
    rw [hinf_eq, hsup_eq]
    exact hB2_pos.trans hB2_lt_B1
  have hN0 : normalizedBetweenness W sampleCycleGraph 0 = 0 :=
    normalizedBetweenness_eq_zero_of_isMin W sampleCycleGraph hmin_all
  have hN1 : normalizedBetweenness W sampleCycleGraph 1 = 1 :=
    normalizedBetweenness_eq_one_of_isMax W sampleCycleGraph hspan hmax_all
  have hN2_pos : 0 < normalizedBetweenness W sampleCycleGraph 2 := by
    rw [normalizedBetweenness_def, hinf_eq, hsup_eq, sub_zero, sub_zero]
    exact div_pos hB2_pos (hB2_pos.trans hB2_lt_B1)
  have hN2_lt : normalizedBetweenness W sampleCycleGraph 2 < 1 := by
    rw [normalizedBetweenness_def, hinf_eq, hsup_eq, sub_zero, sub_zero,
      div_lt_one (hB2_pos.trans hB2_lt_B1)]
    exact hB2_lt_B1
  exact ⟨hB0, hB2_pos, hB2_lt_B1, hN0, hN2_pos, hN2_lt, hN1⟩

end ConcreteWitness

end Papers.arxiv_1907_05781

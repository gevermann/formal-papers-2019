module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel LeJeune, Richard G. Baraniuk,
   Reinhard Heckel, "Adaptive Estimation for Approximate k-Nearest-Neighbor Computations",
   arXiv:1902.09465, https://arxiv.org/abs/1902.09465. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fin.Tuple.Sort

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Algorithm 1 for Adaptive Approximate k-Nearest Neighbors

This module defines the Euclidean approximate `k`-nearest-neighbor setup, normalized squared
distances, non-asymptotic LIL confidence bounds, sorting partitions, LUCB selection indices,
the Adaptive `k`-NN algorithm (Algorithm 1, `alg:HLUCB`), bad-arm events, and complexity
functions from LeJeune, Baraniuk, and Heckel (`arXiv:1902.09465`, Sections 3, 4, 6, 7).

## Main definitions

* `Papers.arxiv_1902_09465.IsHalfBounded`, `Papers.arxiv_1902_09465.IsBinaryHalf`:
  `ℓ_∞` normalization (`‖v‖_∞ ≤ 1/2`) and binary coordinate (`v_j ∈ {-1/2, 1/2}`) predicates.
* `Papers.arxiv_1902_09465.normalizedSqDist`, `Papers.arxiv_1902_09465.datasetDist`,
  `Papers.arxiv_1902_09465.distGap`: normalized squared `ℓ_2` distances `d_i` and gaps `Δ_{i,j}`.
* `Papers.arxiv_1902_09465.IsKNearestNeighbors`, `Papers.arxiv_1902_09465.HasUniqueKNN`:
  valid `k`-nearest-neighbor sets and uniqueness condition `d_(k) < d_(k+1)`.
* `Papers.arxiv_1902_09465.betaSmall`, `Papers.arxiv_1902_09465.betaGeneral`,
  `Papers.arxiv_1902_09465.alphaRadius`: non-asymptotic LIL confidence bounds from Footnote 2
  and Lemma 3 (`lem:probound`).
* `Papers.arxiv_1902_09465.hatSClose`, `Papers.arxiv_1902_09465.hatSMid`,
  `Papers.arxiv_1902_09465.hatSFar`, `Papers.arxiv_1902_09465.indexQ1`,
  `Papers.arxiv_1902_09465.indexQ2`, `Papers.arxiv_1902_09465.indexB2`,
  `Papers.arxiv_1902_09465.termCond`: partition sets, LUCB arm indices, and termination
  condition (`eq:d_ind`, `eq:blowbupdef`, `eq:termination`).
* `Papers.arxiv_1902_09465.KNNState`, `Papers.arxiv_1902_09465.runAdaptiveKNN`: total
  well-founded execution of Algorithm 1 (`alg:HLUCB`) tracking sample counts, iterations, and
  coordinate evaluations.
* `Papers.arxiv_1902_09465.EventAlpha`, `Papers.arxiv_1902_09465.IsBadArm`,
  `Papers.arxiv_1902_09465.armGap`, `Papers.arxiv_1902_09465.tildeT`,
  `Papers.arxiv_1902_09465.lowerComplexityBound`: concentration event, bad-arm predicate,
  sample thresholds, and lower-bound expression `N_low`.

## Main results

* `Papers.arxiv_1902_09465.normalizedSqDist_mem_Icc`: normalized squared distances lie in `[0, 1]`
  for `‖·‖_∞ ≤ 1/2` points.
* `Papers.arxiv_1902_09465.indexQ1_ne_indexB2`: the two arms selected in each round of
  Algorithm 1 are distinct.
* `Papers.arxiv_1902_09465.runAdaptiveKNN_term`: Algorithm 1 terminates with `termCond` holding.
* `Papers.arxiv_1902_09465.runAdaptiveKNN_correct_of_eventAlpha`: on the concentration event
  `EventAlpha`, Algorithm 1 returns a set of size `k + h` containing a valid `k`-NN set.
-/

public section

namespace Papers.arxiv_1902_09465

open Finset
open scoped BigOperators

/-! ### 1. Euclidean Normalization and Squared Distances -/

/-- A vector `v ∈ ℝ^m` satisfies the standing normalization `‖v‖_∞ ≤ 1/2` (`main.tex:290`). -/
def IsHalfBounded {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ j : Fin m, |v j| ≤ (1 : ℝ) / 2

/-- A vector `v ∈ ℝ^m` has every coordinate in `{-1/2, 1/2}` (`main.tex:519`). -/
def IsBinaryHalf {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ j : Fin m, v j = -((1 : ℝ) / 2) ∨ v j = (1 : ℝ) / 2

/-- Characterization of `IsHalfBounded`. -/
theorem isHalfBounded_iff {m : ℕ} {v : EuclideanSpace ℝ (Fin m)} :
    IsHalfBounded v ↔ ∀ j : Fin m, |v j| ≤ (1 : ℝ) / 2 := by
  rw [IsHalfBounded]

/-- Characterization of `IsBinaryHalf`. -/
theorem isBinaryHalf_iff {m : ℕ} {v : EuclideanSpace ℝ (Fin m)} :
    IsBinaryHalf v ↔ ∀ j : Fin m, v j = -((1 : ℝ) / 2) ∨ v j = (1 : ℝ) / 2 := by
  rw [IsBinaryHalf]

/-- Every vector with coordinates in `{-1/2, 1/2}` satisfies `‖v‖_∞ ≤ 1/2`. -/
theorem isHalfBounded_of_isBinaryHalf {m : ℕ} {v : EuclideanSpace ℝ (Fin m)}
    (hv : IsBinaryHalf v) : IsHalfBounded v := by
  intro j
  rcases hv j with h | h <;> rw [h] <;> norm_num

/-- Single-coordinate squared difference `|[y]_j - [x]_j|^2` (`main.tex:316`). -/
def coordSqDiff {m : ℕ} (x y : EuclideanSpace ℝ (Fin m)) (j : Fin m) : ℝ :=
  (y j - x j) ^ 2

/-- Formula for `coordSqDiff`. -/
theorem coordSqDiff_eq {m : ℕ} (x y : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    coordSqDiff x y j = (y j - x j) ^ 2 := by
  rw [coordSqDiff]

/-- Every coordinate squared difference is nonnegative. -/
theorem coordSqDiff_nonneg {m : ℕ} (x y : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    0 ≤ coordSqDiff x y j :=
  sq_nonneg _

/-- Under `‖x‖_∞ ≤ 1/2` and `‖y‖_∞ ≤ 1/2`, each coordinate squared difference lies in `[0, 1]`. -/
theorem coordSqDiff_le_one {m : ℕ} {x y : EuclideanSpace ℝ (Fin m)}
    (hx : IsHalfBounded x) (hy : IsHalfBounded y) (j : Fin m) :
    coordSqDiff x y j ≤ 1 := by
  rw [coordSqDiff_eq]
  have habs : |y j - x j| ≤ 1 := by
    calc |y j - x j| ≤ |y j| + |x j| := abs_sub (y j) (x j)
      _ ≤ 1 / 2 + 1 / 2 := add_le_add (hy j) (hx j)
      _ = 1 := by norm_num
  have hsq : |y j - x j| ^ 2 ≤ 1 ^ 2 :=
    sq_le_sq' (by linarith [abs_nonneg (y j - x j)]) habs
  simpa [sq_abs] using hsq

/-- Under `IsBinaryHalf`, each coordinate squared difference is `0` or `1` (`main.tex:702-703`). -/
theorem coordSqDiff_zero_or_one_of_isBinaryHalf {m : ℕ} {x y : EuclideanSpace ℝ (Fin m)}
    (hx : IsBinaryHalf x) (hy : IsBinaryHalf y) (j : Fin m) :
    coordSqDiff x y j = 0 ∨ coordSqDiff x y j = 1 := by
  rw [coordSqDiff_eq]
  rcases hx j with hx' | hx' <;> rcases hy j with hy' | hy' <;> rw [hx', hy'] <;> norm_num

/-- Normalized squared `ℓ_2` distance `d(x, y) = (1 / m) ‖x - y‖_2^2` (`main.tex:311`). -/
noncomputable def normalizedSqDist {m : ℕ} (x y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ‖x - y‖ ^ 2 / (m : ℝ)

/-- Average-of-coordinates formula for `normalizedSqDist`. -/
theorem normalizedSqDist_eq_avg {m : ℕ} (x y : EuclideanSpace ℝ (Fin m)) :
    normalizedSqDist x y = (∑ j : Fin m, coordSqDiff x y j) / (m : ℝ) := by
  rw [normalizedSqDist, PiLp.norm_sq_eq_of_L2]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coordSqDiff_eq, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  ring

/-- `normalizedSqDist` is nonnegative. -/
theorem normalizedSqDist_nonneg {m : ℕ} (x y : EuclideanSpace ℝ (Fin m)) :
    0 ≤ normalizedSqDist x y :=
  div_nonneg (sq_nonneg _) (Nat.cast_nonneg m)

/-- Under `‖x‖_∞ ≤ 1/2` and `‖y‖_∞ ≤ 1/2`, `normalizedSqDist x y ≤ 1`. -/
theorem normalizedSqDist_le_one {m : ℕ} (hm : 0 < m) {x y : EuclideanSpace ℝ (Fin m)}
    (hx : IsHalfBounded x) (hy : IsHalfBounded y) :
    normalizedSqDist x y ≤ 1 := by
  rw [normalizedSqDist_eq_avg]
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [div_le_one hmR]
  calc ∑ j : Fin m, coordSqDiff x y j
      ≤ ∑ _j : Fin m, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ coordSqDiff_le_one hx hy j
    _ = (m : ℝ) := by simp

/-- Normalized squared distance lies in `[0, 1]` for `‖·‖_∞ ≤ 1/2` points. -/
theorem normalizedSqDist_mem_Icc {m : ℕ} (hm : 0 < m) {x y : EuclideanSpace ℝ (Fin m)}
    (hx : IsHalfBounded x) (hy : IsHalfBounded y) :
    normalizedSqDist x y ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨normalizedSqDist_nonneg x y, normalizedSqDist_le_one hm hx hy⟩

/-- Vector of normalized squared distances `d_i = (1 / m) ‖x - x_i‖_2^2` for dataset `X`. -/
noncomputable def datasetDist {n m : ℕ} (x : EuclideanSpace ℝ (Fin m))
    (X : Fin n → EuclideanSpace ℝ (Fin m)) (i : Fin n) : ℝ :=
  normalizedSqDist x (X i)

/-- Formula for `datasetDist`. -/
theorem datasetDist_apply {n m : ℕ} (x : EuclideanSpace ℝ (Fin m))
    (X : Fin n → EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    datasetDist x X i = normalizedSqDist x (X i) := by
  rw [datasetDist]

/-- Distance gap `Δ_{i,j} = d_i - d_j` (`main.tex:455`). -/
def distGap {n : ℕ} (d : Fin n → ℝ) (i j : Fin n) : ℝ :=
  d i - d j

/-- Formula for `distGap`. -/
theorem distGap_eq_sub {n : ℕ} (d : Fin n → ℝ) (i j : Fin n) :
    distGap d i j = d i - d j := by
  rw [distGap]

/-! ### 2. Nearest Neighbors and Sorted Distances -/

/-- The sorted distance vector `d ∘ Tuple.sort d`. -/
noncomputable def sortedDist {n : ℕ} (d : Fin n → ℝ) : Fin n → ℝ :=
  d ∘ Tuple.sort d

/-- `sortedDist d` is nondecreasing. -/
theorem monotone_sortedDist {n : ℕ} (d : Fin n → ℝ) : Monotone (sortedDist d) :=
  Tuple.monotone_sort d

/-- Formula relating `sortedDist` and `Tuple.sort`. -/
theorem sortedDist_apply {n : ℕ} (d : Fin n → ℝ) (a : Fin n) :
    sortedDist d a = d (Tuple.sort d a) := by
  rw [sortedDist, Function.comp_apply]

/-- If `d` is already nondecreasing, then `sortedDist d = d`. -/
theorem sortedDist_eq_self_of_monotone {n : ℕ} {d : Fin n → ℝ} (hd : Monotone d) :
    sortedDist d = d := by
  rw [sortedDist, Tuple.sort_eq_refl_iff_monotone.mpr hd]
  rfl

/-- `S` is a valid set of `k` nearest neighbors for distances `d`: it has cardinality `k` and
every point in `S` is at least as close as every point outside `S`. -/
def IsKNearestNeighbors {n : ℕ} (d : Fin n → ℝ) (k : ℕ) (S : Finset (Fin n)) : Prop :=
  S.card = k ∧ ∀ i ∈ S, ∀ j ∉ S, d i ≤ d j

/-- Characterization of `IsKNearestNeighbors`. -/
theorem isKNearestNeighbors_iff {n : ℕ} {d : Fin n → ℝ} {k : ℕ} {S : Finset (Fin n)} :
    IsKNearestNeighbors d k S ↔ S.card = k ∧ ∀ i ∈ S, ∀ j ∉ S, d i ≤ d j := by
  rw [IsKNearestNeighbors]

/-- The canonical set of `k` nearest neighbors selected by `Tuple.sort d`. -/
noncomputable def canonicalKNNSet {n : ℕ} (d : Fin n → ℝ) (k : ℕ) : Finset (Fin n) :=
  (Finset.univ.filter fun a : Fin n ↦ a.1 < k).image (Tuple.sort d)

/-- Membership in `canonicalKNNSet`. -/
theorem mem_canonicalKNNSet_iff {n : ℕ} {d : Fin n → ℝ} {k : ℕ} {i : Fin n} :
    i ∈ canonicalKNNSet d k ↔ ((Tuple.sort d).symm i).1 < k := by
  classical
  simp only [canonicalKNNSet, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa using ha
  · intro h
    exact ⟨(Tuple.sort d).symm i, h, by simp⟩

/-- Cardinality of `Finset.univ.filter (fun a : Fin n ↦ a.1 < k)` is `k` when `k ≤ n`. -/
private theorem card_filter_lt_fin {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter fun a : Fin n ↦ a.1 < k).card = k := by
  refine (Finset.card_bij (t := (Finset.univ : Finset (Fin k)))
    (fun a ha ↦ ⟨a.1, (mem_filter.mp ha).2⟩)
    (fun _ _ ↦ mem_univ _) ?_ ?_).trans (Fintype.card_fin k)
  · intro a₁ _ a₂ _ h
    exact Fin.ext (Fin.mk.inj h)
  · intro b _
    exact ⟨⟨b.1, b.2.trans_le hk⟩, mem_filter.mpr ⟨mem_univ _, b.2⟩, rfl⟩

/-- `canonicalKNNSet d k` has cardinality `k` whenever `k ≤ n`. -/
theorem canonicalKNNSet_card {n : ℕ} (d : Fin n → ℝ) {k : ℕ} (hk : k ≤ n) :
    (canonicalKNNSet d k).card = k := by
  classical
  rw [canonicalKNNSet, Finset.card_image_of_injective _ (Tuple.sort d).injective]
  exact card_filter_lt_fin hk

/-- `canonicalKNNSet d k` is always a valid `k`-nearest-neighbor set when `k ≤ n`. -/
theorem isKNearestNeighbors_canonicalKNNSet {n : ℕ} (d : Fin n → ℝ) {k : ℕ} (hk : k ≤ n) :
    IsKNearestNeighbors d k (canonicalKNNSet d k) := by
  refine ⟨canonicalKNNSet_card d hk, fun i hi j hj ↦ ?_⟩
  rw [mem_canonicalKNNSet_iff] at hi hj
  have hle : (Tuple.sort d).symm i ≤ (Tuple.sort d).symm j :=
    Fin.le_def.mpr (by omega)
  have hmono := monotone_sortedDist d hle
  simpa [sortedDist_apply] using hmono

/-- The `k`-th smallest distance is strictly smaller than the `(k + 1)`-th smallest distance,
ensuring a unique set of `k` nearest neighbors. -/
def HasUniqueKNN {n : ℕ} (d : Fin n → ℝ) (k : ℕ) (hk : 1 ≤ k) (hkn : k < n) : Prop :=
  sortedDist d ⟨k - 1, by omega⟩ < sortedDist d ⟨k, hkn⟩

/-- Characterization of `HasUniqueKNN`. -/
theorem hasUniqueKNN_iff {n : ℕ} {d : Fin n → ℝ} {k : ℕ} {hk : 1 ≤ k} {hkn : k < n} :
    HasUniqueKNN d k hk hkn ↔ sortedDist d ⟨k - 1, by omega⟩ < sortedDist d ⟨k, hkn⟩ := by
  rw [HasUniqueKNN]

/-- Under `HasUniqueKNN`, the `k`-nearest-neighbor set is uniquely `canonicalKNNSet d k`. -/
theorem eq_canonicalKNNSet_of_hasUniqueKNN {n : ℕ} {d : Fin n → ℝ} {k : ℕ}
    {hk : 1 ≤ k} {hkn : k < n} (hu : HasUniqueKNN d k hk hkn) {S : Finset (Fin n)}
    (hS : IsKNearestNeighbors d k S) : S = canonicalKNNSet d k := by
  rw [hasUniqueKNN_iff] at hu
  refine Finset.eq_of_subset_of_card_le ?_ (by rw [hS.1, canonicalKNNSet_card d hkn.le])
  intro i hi
  by_contra hnot
  have hsub : ¬ canonicalKNNSet d k ⊆ S := by
    intro hsub
    have heq := Finset.eq_of_subset_of_card_le hsub
      (by rw [hS.1, canonicalKNNSet_card d hkn.le])
    exact hnot (heq ▸ hi)
  obtain ⟨j, hjC, hjS⟩ := Finset.not_subset.mp hsub
  have hij : d i ≤ d j := hS.2 i hi j hjS
  rw [mem_canonicalKNNSet_iff] at hnot hjC
  have h1 : d j ≤ sortedDist d ⟨k - 1, by omega⟩ := by
    have hle : (Tuple.sort d).symm j ≤ ⟨k - 1, by omega⟩ := Fin.le_def.mpr (by dsimp; omega)
    have hm := monotone_sortedDist d hle
    rwa [sortedDist_apply, Equiv.apply_symm_apply] at hm
  have h2 : sortedDist d ⟨k, hkn⟩ ≤ d i := by
    have hle : (⟨k, hkn⟩ : Fin n) ≤ (Tuple.sort d).symm i := Fin.le_def.mpr (by dsimp; omega)
    have hm := monotone_sortedDist d hle
    rwa [sortedDist_apply (a := (Tuple.sort d).symm i), Equiv.apply_symm_apply] at hm
  linarith

/-! ### 3. Non-Asymptotic LIL Confidence Bounds -/

/-- Footnote 2 confidence function `β(u, δ') = log(1/δ') + 3 log log(1/δ') + 1.5 log(1 + log u)`
for `δ ∈ (0, 0.05)` (`main.tex:329-330`). -/
noncomputable def betaSmall (u : ℕ) (δ' : ℝ) : ℝ :=
  Real.log (1 / δ') + 3 * Real.log (Real.log (1 / δ')) +
    ((3 : ℝ) / 2) * Real.log (1 + Real.log (u : ℝ))

/-- Lemma 3 confidence function `β(u, δ') = 2 log(125 log(1.12 u) / δ')` for any `δ ∈ (0, 1)`
(`main.tex:581`). -/
noncomputable def betaGeneral (u : ℕ) (δ' : ℝ) : ℝ :=
  2 * Real.log (125 * Real.log (((28 : ℝ) / 25) * (u : ℝ)) / δ')

/-- Confidence radius `α(u) = √(2 β(u, δ') / u)` (`main.tex:327-328, 580`). -/
noncomputable def alphaRadius (β : ℕ → ℝ → ℝ) (δ' : ℝ) (u : ℕ) : ℝ :=
  Real.sqrt (2 * β u δ' / (u : ℝ))

/-- Formula for `betaSmall`. -/
theorem betaSmall_eq (u : ℕ) (δ' : ℝ) :
    betaSmall u δ' = Real.log (1 / δ') + 3 * Real.log (Real.log (1 / δ')) +
      ((3 : ℝ) / 2) * Real.log (1 + Real.log (u : ℝ)) := by
  rw [betaSmall]

/-- Formula for `betaGeneral`. -/
theorem betaGeneral_eq (u : ℕ) (δ' : ℝ) :
    betaGeneral u δ' = 2 * Real.log (125 * Real.log (((28 : ℝ) / 25) * (u : ℝ)) / δ') := by
  rw [betaGeneral]

/-- Formula for `alphaRadius`. -/
theorem alphaRadius_eq (β : ℕ → ℝ → ℝ) (δ' : ℝ) (u : ℕ) :
    alphaRadius β δ' u = Real.sqrt (2 * β u δ' / (u : ℝ)) := by
  rw [alphaRadius]

/-- `alphaRadius` is always nonnegative. -/
theorem alphaRadius_nonneg (β : ℕ → ℝ → ℝ) (δ' : ℝ) (u : ℕ) :
    0 ≤ alphaRadius β δ' u :=
  Real.sqrt_nonneg _

/-- Effective confidence radius in Algorithm 1: equals `α u` for `u < m` and `0` once `u ≥ m`
when the exact distance is computed (`main.tex:369`). -/
def effAlpha (m : ℕ) (α : ℕ → ℝ) (u : ℕ) : ℝ :=
  if u < m then α u else 0

/-- `effAlpha` at `u < m`. -/
theorem effAlpha_of_lt {m u : ℕ} (α : ℕ → ℝ) (h : u < m) :
    effAlpha m α u = α u := by
  rw [effAlpha, ite_eq_left h]

/-- `effAlpha` at `m ≤ u`. -/
theorem effAlpha_of_ge {m u : ℕ} (α : ℕ → ℝ) (h : m ≤ u) :
    effAlpha m α u = 0 := by
  rw [effAlpha, ite_eq_right (not_lt.mpr h)]

/-- `effAlpha` is nonnegative whenever `α` is nonnegative. -/
theorem effAlpha_nonneg {m : ℕ} {α : ℕ → ℝ} (hα : ∀ u, 0 ≤ α u) (u : ℕ) :
    0 ≤ effAlpha m α u := by
  unfold effAlpha
  split_ifs
  · exact hα u
  · exact le_rfl

/-- Empirical mean `(1 / u) ∑_{r < u} Y r` of the first `u` samples (`main.tex:315-316`). -/
noncomputable def empiricalMean (Y : ℕ → ℝ) (u : ℕ) : ℝ :=
  (∑ r ∈ Finset.range u, Y r) / (u : ℝ)

/-- Formula for `empiricalMean`. -/
theorem empiricalMean_eq (Y : ℕ → ℝ) (u : ℕ) :
    empiricalMean Y u = (∑ r ∈ Finset.range u, Y r) / (u : ℝ) := by
  rw [empiricalMean]

/-- Incremental update identity matching Algorithm 1 (`main.tex:367-368`). -/
theorem empiricalMean_succ (Y : ℕ → ℝ) (u : ℕ) :
    empiricalMean Y (u + 1) =
      ((u : ℝ) / ((u + 1 : ℕ) : ℝ)) * empiricalMean Y u +
        (1 / ((u + 1 : ℕ) : ℝ)) * Y u := by
  rw [empiricalMean_eq, empiricalMean_eq, Finset.sum_range_succ]
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · simp
  · have huR : (u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hu.ne'
    have hu1R : ((u + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero u)
    field_simp

/-- Effective distance estimate in Algorithm 1: equals `empiricalMean (Y i) (T i)` when `T i < m`,
and exact `d i` once `T i ≥ m` (`main.tex:369`). -/
noncomputable def effEmpiricalDist {n : ℕ} (m : ℕ) (d : Fin n → ℝ) (Y : Fin n → ℕ → ℝ)
    (T : Fin n → ℕ) (i : Fin n) : ℝ :=
  if T i < m then empiricalMean (Y i) (T i) else d i

/-- `effEmpiricalDist` when `T i < m`. -/
theorem effEmpiricalDist_of_lt {n m : ℕ} (d : Fin n → ℝ) (Y : Fin n → ℕ → ℝ)
    (T : Fin n → ℕ) {i : Fin n} (h : T i < m) :
    effEmpiricalDist m d Y T i = empiricalMean (Y i) (T i) := by
  rw [effEmpiricalDist, ite_eq_left h]

/-- `effEmpiricalDist` when `m ≤ T i`. -/
theorem effEmpiricalDist_of_ge {n m : ℕ} (d : Fin n → ℝ) (Y : Fin n → ℕ → ℝ)
    (T : Fin n → ℕ) {i : Fin n} (h : m ≤ T i) :
    effEmpiricalDist m d Y T i = d i := by
  rw [effEmpiricalDist, ite_eq_right (not_lt.mpr h)]

/-! ### 4. Partition Sets, LUCB Arm Indices, and Termination Condition -/

/-- Estimated close set `Ŝ_close = {(1), ..., (k)}` (`main.tex:348`). -/
noncomputable def hatSClose {n : ℕ} (dhat : Fin n → ℝ) (k : ℕ) : Finset (Fin n) :=
  canonicalKNNSet dhat k

/-- Estimated middle set `Ŝ_middle = {(k+1), ..., (k+h)}` (`main.tex:349`). -/
noncomputable def hatSMid {n : ℕ} (dhat : Fin n → ℝ) (k h : ℕ) : Finset (Fin n) :=
  (Finset.univ.filter fun a : Fin n ↦ k ≤ a.1 ∧ a.1 < k + h).image (Tuple.sort dhat)

/-- Estimated far set `Ŝ_far = {(k+1+h), ..., (n)}` (`main.tex:348`). -/
noncomputable def hatSFar {n : ℕ} (dhat : Fin n → ℝ) (k h : ℕ) : Finset (Fin n) :=
  (Finset.univ.filter fun a : Fin n ↦ k + h ≤ a.1).image (Tuple.sort dhat)

/-- Returned set `Ŝ = {(1), ..., (k+h)} = Ŝ_close ∪ Ŝ_middle` (`main.tex:306, 380`). -/
noncomputable def hatS {n : ℕ} (dhat : Fin n → ℝ) (k h : ℕ) : Finset (Fin n) :=
  canonicalKNNSet dhat (k + h)

/-- Membership in `hatSClose`. -/
theorem mem_hatSClose_iff {n : ℕ} {dhat : Fin n → ℝ} {k : ℕ} {i : Fin n} :
    i ∈ hatSClose dhat k ↔ ((Tuple.sort dhat).symm i).1 < k :=
  mem_canonicalKNNSet_iff

/-- Membership in `hatSMid`. -/
theorem mem_hatSMid_iff {n : ℕ} {dhat : Fin n → ℝ} {k h : ℕ} {i : Fin n} :
    i ∈ hatSMid dhat k h ↔
      k ≤ ((Tuple.sort dhat).symm i).1 ∧ ((Tuple.sort dhat).symm i).1 < k + h := by
  classical
  simp only [hatSMid, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa using ha
  · intro hi
    exact ⟨(Tuple.sort dhat).symm i, hi, by simp⟩

/-- Membership in `hatSFar`. -/
theorem mem_hatSFar_iff {n : ℕ} {dhat : Fin n → ℝ} {k h : ℕ} {i : Fin n} :
    i ∈ hatSFar dhat k h ↔ k + h ≤ ((Tuple.sort dhat).symm i).1 := by
  classical
  simp only [hatSFar, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa using ha
  · intro hi
    exact ⟨(Tuple.sort dhat).symm i, hi, by simp⟩

/-- Membership in `hatS`. -/
theorem mem_hatS_iff {n : ℕ} {dhat : Fin n → ℝ} {k h : ℕ} {i : Fin n} :
    i ∈ hatS dhat k h ↔ ((Tuple.sort dhat).symm i).1 < k + h :=
  mem_canonicalKNNSet_iff

/-- Cardinality of `hatSClose`. -/
theorem hatSClose_card {n : ℕ} (dhat : Fin n → ℝ) {k : ℕ} (hk : k ≤ n) :
    (hatSClose dhat k).card = k :=
  canonicalKNNSet_card dhat hk

/-- Cardinality of `hatS`. -/
theorem hatS_card {n : ℕ} (dhat : Fin n → ℝ) {k h : ℕ} (hkh : k + h ≤ n) :
    (hatS dhat k h).card = k + h :=
  canonicalKNNSet_card dhat hkh

/-- `hatS` is the disjoint union `hatSClose ∪ hatSMid`. -/
theorem hatS_eq_union {n : ℕ} (dhat : Fin n → ℝ) (k h : ℕ) :
    hatS dhat k h = hatSClose dhat k ∪ hatSMid dhat k h := by
  ext i
  simp only [mem_hatS_iff, mem_union, mem_hatSClose_iff, mem_hatSMid_iff]
  omega

/-- `hatS` and `hatSFar` are complementary subsets of `Finset.univ`. -/
theorem hatS_eq_sdiff_hatSFar {n : ℕ} (dhat : Fin n → ℝ) (k h : ℕ) :
    hatS dhat k h = Finset.univ \ hatSFar dhat k h := by
  ext i
  simp only [mem_hatS_iff, mem_sdiff, mem_univ, mem_hatSFar_iff, true_and, not_le]

/-- `hatSClose` and `hatSMid` are disjoint. -/
theorem disjoint_hatSClose_hatSMid {n : ℕ} (dhat : Fin n → ℝ) (k h : ℕ) :
    Disjoint (hatSClose dhat k) (hatSMid dhat k h) := by
  rw [Finset.disjoint_left]
  intro i hi1 hi2
  rw [mem_hatSClose_iff] at hi1
  rw [mem_hatSMid_iff] at hi2
  omega

/-- `hatSClose` and `hatSFar` are disjoint. -/
theorem disjoint_hatSClose_hatSFar {n : ℕ} (dhat : Fin n → ℝ) (k h : ℕ) :
    Disjoint (hatSClose dhat k) (hatSFar dhat k h) := by
  rw [Finset.disjoint_left]
  intro i hi1 hi2
  rw [mem_hatSClose_iff] at hi1
  rw [mem_hatSFar_iff] at hi2
  omega

/-- `hatSMid` and `hatSFar` are disjoint. -/
theorem disjoint_hatSMid_hatSFar {n : ℕ} (dhat : Fin n → ℝ) (k h : ℕ) :
    Disjoint (hatSMid dhat k h) (hatSFar dhat k h) := by
  rw [Finset.disjoint_left]
  intro i hi1 hi2
  rw [mem_hatSMid_iff] at hi1
  rw [mem_hatSFar_iff] at hi2
  omega

/-- Cardinality of `hatSFar`. -/
theorem hatSFar_card {n : ℕ} (dhat : Fin n → ℝ) {k h : ℕ} (hkh : k + h ≤ n) :
    (hatSFar dhat k h).card = n - (k + h) := by
  have h1 : (hatS dhat k h).card + (hatSFar dhat k h).card = n := by
    have hdisj : Disjoint (hatS dhat k h) (hatSFar dhat k h) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      rw [mem_hatS_iff] at hi1
      rw [mem_hatSFar_iff] at hi2
      omega
    have hunion : hatS dhat k h ∪ hatSFar dhat k h = Finset.univ := by
      ext i
      simp only [mem_union, mem_hatS_iff, mem_hatSFar_iff, mem_univ, iff_true]
      omega
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
  rw [hatS_card dhat hkh] at h1
  omega

/-- Cardinality of `hatSMid`. -/
theorem hatSMid_card {n : ℕ} (dhat : Fin n → ℝ) {k h : ℕ} (hkh : k + h ≤ n) :
    (hatSMid dhat k h).card = h := by
  have h1 := hatS_card dhat hkh
  rw [hatS_eq_union, Finset.card_union_of_disjoint (disjoint_hatSClose_hatSMid dhat k h),
    hatSClose_card dhat (by omega)] at h1
  omega

/-- `hatSClose` is nonempty when `1 ≤ k` and `k ≤ n`. -/
theorem hatSClose_nonempty {n : ℕ} (dhat : Fin n → ℝ) {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (hatSClose dhat k).Nonempty := by
  rw [← Finset.card_pos, hatSClose_card dhat hkn]
  omega

/-- `hatSFar` is nonempty when `k + h < n`. -/
theorem hatSFar_nonempty {n : ℕ} (dhat : Fin n → ℝ) {k h : ℕ} (hkhn : k + h < n) :
    (hatSFar dhat k h).Nonempty := by
  rw [← Finset.card_pos, hatSFar_card dhat hkhn.le]
  omega

/-- Ordering property: every item in `hatSClose` has `dhat` at most every item in `hatSMid`. -/
theorem dhat_le_of_mem_hatSClose_hatSMid {n : ℕ} {dhat : Fin n → ℝ} {k h : ℕ} {i j : Fin n}
    (hi : i ∈ hatSClose dhat k) (hj : j ∈ hatSMid dhat k h) : dhat i ≤ dhat j := by
  rw [mem_hatSClose_iff] at hi
  rw [mem_hatSMid_iff] at hj
  have hle : (Tuple.sort dhat).symm i ≤ (Tuple.sort dhat).symm j := Fin.le_def.mpr (by omega)
  simpa [sortedDist_apply] using monotone_sortedDist dhat hle

/-- Ordering property: every item in `hatSClose` has `dhat` at most every item in `hatSFar`. -/
theorem dhat_le_of_mem_hatSClose_hatSFar {n : ℕ} {dhat : Fin n → ℝ} {k h : ℕ} {i j : Fin n}
    (hi : i ∈ hatSClose dhat k) (hj : j ∈ hatSFar dhat k h) : dhat i ≤ dhat j := by
  rw [mem_hatSClose_iff] at hi
  rw [mem_hatSFar_iff] at hj
  have hle : (Tuple.sort dhat).symm i ≤ (Tuple.sort dhat).symm j := Fin.le_def.mpr (by omega)
  simpa [sortedDist_apply] using monotone_sortedDist dhat hle

/-- Ordering property: every item in `hatSMid` has `dhat` at most every item in `hatSFar`. -/
theorem dhat_le_of_mem_hatSMid_hatSFar {n : ℕ} {dhat : Fin n → ℝ} {k h : ℕ} {i j : Fin n}
    (hi : i ∈ hatSMid dhat k h) (hj : j ∈ hatSFar dhat k h) : dhat i ≤ dhat j := by
  rw [mem_hatSMid_iff] at hi
  rw [mem_hatSFar_iff] at hj
  have hle : (Tuple.sort dhat).symm i ≤ (Tuple.sort dhat).symm j := Fin.le_def.mpr (by omega)
  simpa [sortedDist_apply] using monotone_sortedDist dhat hle

/-- Deterministic `argmax` on a nonempty `Finset (Fin n)`, breaking ties toward the smallest
index. -/
noncomputable def argmaxFinset {n : ℕ} (s : Finset (Fin n)) (hs : s.Nonempty) (f : Fin n → ℝ) :
    Fin n := by
  classical
  let M := s.filter fun i ↦ ∀ j ∈ s, f j ≤ f i
  have hM : M.Nonempty := by
    obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image s f hs
    exact ⟨i, mem_filter.mpr ⟨hi, hmax⟩⟩
  exact M.min' hM

/-- `argmaxFinset` returns a member of `s`. -/
theorem argmaxFinset_mem {n : ℕ} (s : Finset (Fin n)) (hs : s.Nonempty) (f : Fin n → ℝ) :
    argmaxFinset s hs f ∈ s := by
  classical
  unfold argmaxFinset
  exact (mem_filter.mp (Finset.min'_mem (s.filter fun i ↦ ∀ j ∈ s, f j ≤ f i) _)).1

/-- `argmaxFinset` maximizes `f` over `s`. -/
theorem le_argmaxFinset {n : ℕ} (s : Finset (Fin n)) (hs : s.Nonempty) (f : Fin n → ℝ)
    {j : Fin n} (hj : j ∈ s) : f j ≤ f (argmaxFinset s hs f) := by
  classical
  unfold argmaxFinset
  exact (mem_filter.mp (Finset.min'_mem (s.filter fun i ↦ ∀ k ∈ s, f k ≤ f i) _)).2 j hj

/-- Deterministic `argmin` on a nonempty `Finset (Fin n)`, breaking ties toward the smallest
index. -/
noncomputable def argminFinset {n : ℕ} (s : Finset (Fin n)) (hs : s.Nonempty) (f : Fin n → ℝ) :
    Fin n := by
  classical
  let M := s.filter fun i ↦ ∀ j ∈ s, f i ≤ f j
  have hM : M.Nonempty := by
    obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image s f hs
    exact ⟨i, mem_filter.mpr ⟨hi, hmin⟩⟩
  exact M.min' hM

/-- `argminFinset` returns a member of `s`. -/
theorem argminFinset_mem {n : ℕ} (s : Finset (Fin n)) (hs : s.Nonempty) (f : Fin n → ℝ) :
    argminFinset s hs f ∈ s := by
  classical
  unfold argminFinset
  exact (mem_filter.mp (Finset.min'_mem (s.filter fun i ↦ ∀ j ∈ s, f i ≤ f j) _)).1

/-- `argminFinset` minimizes `f` over `s`. -/
theorem argminFinset_le {n : ℕ} (s : Finset (Fin n)) (hs : s.Nonempty) (f : Fin n → ℝ)
    {j : Fin n} (hj : j ∈ s) : f (argminFinset s hs f) ≤ f j := by
  classical
  unfold argminFinset
  exact (mem_filter.mp (Finset.min'_mem (s.filter fun i ↦ ∀ k ∈ s, f i ≤ f k) _)).2 j hj

/-- LUCB upper-bound maximizer `q_1 = argmax_{i ∈ Ŝ_close} (d̂_i + α_i)` (`main.tex:342`). -/
noncomputable def indexQ1 {n : ℕ} (dhat α : Fin n → ℝ) {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    Fin n :=
  argmaxFinset (hatSClose dhat k) (hatSClose_nonempty dhat hk hkn) (fun i ↦ dhat i + α i)

/-- LUCB lower-bound minimizer `q_2 = argmin_{i ∈ Ŝ_far} (d̂_i - α_i)` (`main.tex:343`). -/
noncomputable def indexQ2 {n : ℕ} (dhat α : Fin n → ℝ) {k h : ℕ} (hkhn : k + h < n) : Fin n :=
  argminFinset (hatSFar dhat k h) (hatSFar_nonempty dhat hkhn) (fun i ↦ dhat i - α i)

/-- Confidence-width maximizer `b_2 = argmax_{i ∈ {q_2} ∪ Ŝ_middle} α_i` (`eq:blowbupdef`,
`main.tex:361`). -/
noncomputable def indexB2 {n : ℕ} (dhat α : Fin n → ℝ) {k h : ℕ} (hkhn : k + h < n) : Fin n :=
  argmaxFinset (insert (indexQ2 dhat α hkhn) (hatSMid dhat k h))
    (Finset.insert_nonempty _ _) α

/-- `indexQ1` lies in `hatSClose`. -/
theorem indexQ1_mem_hatSClose {n : ℕ} (dhat α : Fin n → ℝ) {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    indexQ1 dhat α hk hkn ∈ hatSClose dhat k :=
  argmaxFinset_mem _ _ _

/-- Maximality property of `indexQ1`. -/
theorem le_indexQ1 {n : ℕ} (dhat α : Fin n → ℝ) {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {i : Fin n} (hi : i ∈ hatSClose dhat k) :
    dhat i + α i ≤ dhat (indexQ1 dhat α hk hkn) + α (indexQ1 dhat α hk hkn) :=
  le_argmaxFinset (hatSClose dhat k) (hatSClose_nonempty dhat hk hkn) (fun j ↦ dhat j + α j) hi

/-- `indexQ2` lies in `hatSFar`. -/
theorem indexQ2_mem_hatSFar {n : ℕ} (dhat α : Fin n → ℝ) {k h : ℕ} (hkhn : k + h < n) :
    indexQ2 dhat α hkhn ∈ hatSFar dhat k h :=
  argminFinset_mem _ _ _

/-- Minimality property of `indexQ2`. -/
theorem indexQ2_le {n : ℕ} (dhat α : Fin n → ℝ) {k h : ℕ} (hkhn : k + h < n)
    {i : Fin n} (hi : i ∈ hatSFar dhat k h) :
    dhat (indexQ2 dhat α hkhn) - α (indexQ2 dhat α hkhn) ≤ dhat i - α i :=
  argminFinset_le (hatSFar dhat k h) (hatSFar_nonempty dhat hkhn) (fun j ↦ dhat j - α j) hi

/-- `indexB2` lies in `{indexQ2} ∪ hatSMid`. -/
theorem indexB2_mem {n : ℕ} (dhat α : Fin n → ℝ) {k h : ℕ} (hkhn : k + h < n) :
    indexB2 dhat α hkhn ∈ insert (indexQ2 dhat α hkhn) (hatSMid dhat k h) :=
  argmaxFinset_mem _ _ _

/-- Maximality property of `indexB2`. -/
theorem le_indexB2 {n : ℕ} (dhat α : Fin n → ℝ) {k h : ℕ} (hkhn : k + h < n)
    {i : Fin n} (hi : i ∈ insert (indexQ2 dhat α hkhn) (hatSMid dhat k h)) :
    α i ≤ α (indexB2 dhat α hkhn) :=
  le_argmaxFinset (insert (indexQ2 dhat α hkhn) (hatSMid dhat k h))
    (Finset.insert_nonempty _ _) α hi

/-- `α q_2 ≤ α b_2`. -/
theorem alpha_indexQ2_le_indexB2 {n : ℕ} (dhat α : Fin n → ℝ) {k h : ℕ} (hkhn : k + h < n) :
    α (indexQ2 dhat α hkhn) ≤ α (indexB2 dhat α hkhn) :=
  le_indexB2 dhat α hkhn (Finset.mem_insert_self _ _)

/-- `dhat b_2 ≤ dhat q_2`. -/
theorem dhat_indexB2_le_indexQ2 {n : ℕ} (dhat α : Fin n → ℝ) {k h : ℕ} (hkhn : k + h < n) :
    dhat (indexB2 dhat α hkhn) ≤ dhat (indexQ2 dhat α hkhn) := by
  rcases Finset.mem_insert.mp (indexB2_mem dhat α hkhn) with heq | hmid
  · rw [heq]
  · exact dhat_le_of_mem_hatSMid_hatSFar hmid (indexQ2_mem_hatSFar dhat α hkhn)

/-- `dhat q_1 ≤ dhat b_2`. -/
theorem dhat_indexQ1_le_indexB2 {n : ℕ} (dhat α : Fin n → ℝ) {k h : ℕ}
    (hk : 1 ≤ k) (hkhn : k + h < n) :
    dhat (indexQ1 dhat α hk (by omega)) ≤ dhat (indexB2 dhat α hkhn) := by
  rcases Finset.mem_insert.mp (indexB2_mem dhat α hkhn) with heq | hmid
  · rw [heq]
    exact dhat_le_of_mem_hatSClose_hatSFar (indexQ1_mem_hatSClose dhat α hk (by omega))
      (indexQ2_mem_hatSFar dhat α hkhn)
  · exact dhat_le_of_mem_hatSClose_hatSMid (indexQ1_mem_hatSClose dhat α hk (by omega)) hmid

/-- `indexQ1` and `indexB2` are always distinct arms. -/
theorem indexQ1_ne_indexB2 {n : ℕ} (dhat α : Fin n → ℝ) {k h : ℕ}
    (hk : 1 ≤ k) (hkhn : k + h < n) :
    indexQ1 dhat α hk (by omega) ≠ indexB2 dhat α hkhn := by
  intro heq
  have hq1 := indexQ1_mem_hatSClose dhat α hk (by omega)
  rw [heq] at hq1
  rcases Finset.mem_insert.mp (indexB2_mem dhat α hkhn) with hb | hb
  · rw [hb] at hq1
    exact Finset.disjoint_left.mp (disjoint_hatSClose_hatSFar dhat k h) hq1
      (indexQ2_mem_hatSFar dhat α hkhn)
  · exact Finset.disjoint_left.mp (disjoint_hatSClose_hatSMid dhat k h) hq1 hb

/-- Termination condition of Algorithm 1: `d̂_{q_1} + α_{q_1} ≤ d̂_{q_2} - α_{q_2}`
(`eq:termination`, `main.tex:373-376`). -/
def termCond {n : ℕ} (dhat α : Fin n → ℝ) {k h : ℕ} (hk : 1 ≤ k) (hkhn : k + h < n) : Prop :=
  dhat (indexQ1 dhat α hk (by omega)) + α (indexQ1 dhat α hk (by omega)) ≤
    dhat (indexQ2 dhat α hkhn) - α (indexQ2 dhat α hkhn)

/-- Characterization of `termCond`. -/
theorem termCond_iff {n : ℕ} {dhat α : Fin n → ℝ} {k h : ℕ} {hk : 1 ≤ k} {hkhn : k + h < n} :
    termCond dhat α hk hkhn ↔
      dhat (indexQ1 dhat α hk (by omega)) + α (indexQ1 dhat α hk (by omega)) ≤
        dhat (indexQ2 dhat α hkhn) - α (indexQ2 dhat α hkhn) := by
  rw [termCond]

/-- If both `α q_1 = 0` and `α b_2 = 0` (with `0 ≤ α`), then `termCond` holds. -/
theorem termCond_of_alpha_zero {n : ℕ} {dhat α : Fin n → ℝ} {k h : ℕ}
    (hk : 1 ≤ k) (hkhn : k + h < n) (hα : ∀ i, 0 ≤ α i)
    (hq1 : α (indexQ1 dhat α hk (by omega)) = 0) (hb2 : α (indexB2 dhat α hkhn) = 0) :
    termCond dhat α hk hkhn := by
  have hq2_le : α (indexQ2 dhat α hkhn) ≤ 0 :=
    (alpha_indexQ2_le_indexB2 dhat α hkhn).trans_eq hb2
  have hq2 : α (indexQ2 dhat α hkhn) = 0 := le_antisymm hq2_le (hα _)
  rw [termCond_iff, hq1, hq2, add_zero, sub_zero]
  exact dhat_le_of_mem_hatSClose_hatSFar (indexQ1_mem_hatSClose dhat α hk (by omega))
    (indexQ2_mem_hatSFar dhat α hkhn)

/-! ### 5. Algorithm 1 (Adaptive k-NN, `alg:HLUCB`) -/

/-- Execution state of Algorithm 1: per-arm sample counters `T_i`, completed loop iterations,
and cumulative coordinate evaluations. -/
@[ext]
structure KNNState (n : ℕ) where
  /-- Current sample counter `T_i` for each arm `i ∈ Fin n`. -/
  counts : Fin n → ℕ
  /-- Number of loop iterations completed so far. -/
  iters : ℕ
  /-- Total coordinate evaluations performed so far. -/
  coordEvals : ℕ

/-- Initial state of Algorithm 1: every arm has `T_i = 1`, `0` iterations, `n` coordinate
evaluations (`main.tex:354-355`). -/
def knnInit (n : ℕ) : KNNState n where
  counts := fun _ ↦ 1
  iters := 0
  coordEvals := n

/-- Termination potential `∑_i (m - counts i)` for Algorithm 1. -/
def knnPotential {n : ℕ} (m : ℕ) (s : KNNState n) : ℕ :=
  ∑ i : Fin n, (m - s.counts i)

/-- Single-arm update in Algorithm 1: if `T_ℓ < m`, increment `T_ℓ`; once `T_ℓ` reaches `m`,
the exact distance is computed (`m` coordinate evaluations plus the sampled coordinate). -/
def knnUpdateCount (m : ℕ) (u : ℕ) : ℕ :=
  if u < m then u + 1 else u

/-- Coordinate evaluation cost for updating a single arm with current count `u`. -/
def knnUpdateCost (m : ℕ) (u : ℕ) : ℕ :=
  if u < m then (if u + 1 = m then m + 1 else 1) else 0

/-- One iteration of Algorithm 1 given current state `s` (`main.tex:356-370`). -/
noncomputable def knnStep {n : ℕ} (m : ℕ) (d : Fin n → ℝ) (Y : Fin n → ℕ → ℝ)
    (α : ℕ → ℝ) {k h : ℕ} (hk : 1 ≤ k) (hkhn : k + h < n) (s : KNNState n) : KNNState n :=
  let dhat := effEmpiricalDist m d Y s.counts
  let a := fun i ↦ effAlpha m α (s.counts i)
  let q1 := indexQ1 dhat a hk (by omega)
  let b2 := indexB2 dhat a hkhn
  { counts := fun i ↦ if i = q1 ∨ i = b2 then knnUpdateCount m (s.counts i) else s.counts i
    iters := s.iters + 1
    coordEvals := s.coordEvals + knnUpdateCost m (s.counts q1) + knnUpdateCost m (s.counts b2) }

/-- When `termCond` does not hold, the potential `knnPotential m` strictly decreases under
`knnStep`. -/
theorem knnPotential_knnStep_lt {n : ℕ} (m : ℕ) (d : Fin n → ℝ) (Y : Fin n → ℕ → ℝ)
    (α : ℕ → ℝ) (hα : ∀ u, 0 ≤ α u) {k h : ℕ} (hk : 1 ≤ k) (hkhn : k + h < n) (s : KNNState n)
    (hnot : ¬ termCond (effEmpiricalDist m d Y s.counts) (fun i ↦ effAlpha m α (s.counts i))
      hk hkhn) :
    knnPotential m (knnStep m d Y α hk hkhn s) < knnPotential m s := by
  classical
  set dhat := effEmpiricalDist m d Y s.counts
  set a := fun i ↦ effAlpha m α (s.counts i)
  set q1 := indexQ1 dhat a hk (by omega)
  set b2 := indexB2 dhat a hkhn
  have hex : s.counts q1 < m ∨ s.counts b2 < m := by
    by_contra hall
    push Not at hall
    have hq1_zero : a q1 = 0 := effAlpha_of_ge α hall.1
    have hb2_zero : a b2 = 0 := effAlpha_of_ge α hall.2
    exact hnot (termCond_of_alpha_zero hk hkhn (fun i ↦ effAlpha_nonneg hα _) hq1_zero hb2_zero)
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ?_
  · dsimp only [knnStep, knnUpdateCount]
    split_ifs <;> omega
  · rcases hex with hlt | hlt
    · refine ⟨q1, mem_univ _, ?_⟩
      change m - (if q1 = q1 ∨ q1 = b2 then knnUpdateCount m (s.counts q1) else s.counts q1) <
        m - s.counts q1
      simp only [true_or, ↓reduceIte, knnUpdateCount, hlt]
      omega
    · refine ⟨b2, mem_univ _, ?_⟩
      change m - (if b2 = q1 ∨ b2 = b2 then knnUpdateCount m (s.counts b2) else s.counts b2) <
        m - s.counts b2
      simp only [or_true, ↓reduceIte, knnUpdateCount, hlt]
      omega

/-- Total well-founded execution of Algorithm 1 (`alg:HLUCB`, `main.tex:352-384`) starting from
state `s`, halting as soon as `termCond` holds. -/
noncomputable def runAdaptiveKNNFrom {n : ℕ} (m : ℕ) (d : Fin n → ℝ) (Y : Fin n → ℕ → ℝ)
    (α : ℕ → ℝ) (hα : ∀ u, 0 ≤ α u) {k h : ℕ} (hk : 1 ≤ k) (hkhn : k + h < n)
    (s : KNNState n) : KNNState n :=
  have : Decidable (termCond (effEmpiricalDist m d Y s.counts)
      (fun i ↦ effAlpha m α (s.counts i)) hk hkhn) := Classical.propDecidable _
  if _hterm : termCond (effEmpiricalDist m d Y s.counts) (fun i ↦ effAlpha m α (s.counts i))
      hk hkhn then
    s
  else
    runAdaptiveKNNFrom m d Y α hα hk hkhn (knnStep m d Y α hk hkhn s)
termination_by knnPotential m s
decreasing_by exact knnPotential_knnStep_lt m d Y α hα hk hkhn s _hterm

/-- Full execution of Algorithm 1 (`alg:HLUCB`) from initialization `knnInit n`. -/
noncomputable def runAdaptiveKNN {n : ℕ} (m : ℕ) (d : Fin n → ℝ) (Y : Fin n → ℕ → ℝ)
    (α : ℕ → ℝ) (hα : ∀ u, 0 ≤ α u) {k h : ℕ} (hk : 1 ≤ k) (hkhn : k + h < n) : KNNState n :=
  runAdaptiveKNNFrom m d Y α hα hk hkhn (knnInit n)

/-- Output subset `Ŝ = {(1), ..., (k + h)}` returned by Algorithm 1 (`main.tex:380`). -/
noncomputable def adaptiveKNNOutput {n : ℕ} (m : ℕ) (d : Fin n → ℝ) (Y : Fin n → ℕ → ℝ)
    (α : ℕ → ℝ) (hα : ∀ u, 0 ≤ α u) {k h : ℕ} (hk : 1 ≤ k) (hkhn : k + h < n) : Finset (Fin n) :=
  let s := runAdaptiveKNN m d Y α hα hk hkhn
  hatS (effEmpiricalDist m d Y s.counts) k h

/-- Loop-invariant induction principle for `runAdaptiveKNNFrom`. -/
theorem runAdaptiveKNNFrom_induction {n : ℕ} (m : ℕ) (d : Fin n → ℝ) (Y : Fin n → ℕ → ℝ)
    (α : ℕ → ℝ) (hα : ∀ u, 0 ≤ α u) {k h : ℕ} (hk : 1 ≤ k) (hkhn : k + h < n)
    (P : KNNState n → Prop)
    (hbase : ∀ s, termCond (effEmpiricalDist m d Y s.counts)
      (fun i ↦ effAlpha m α (s.counts i)) hk hkhn → P s → P s)
    (hstep : ∀ s, ¬ termCond (effEmpiricalDist m d Y s.counts)
      (fun i ↦ effAlpha m α (s.counts i)) hk hkhn → P s → P (knnStep m d Y α hk hkhn s)) :
    ∀ s, P s → P (runAdaptiveKNNFrom m d Y α hα hk hkhn s) := by
  intro s hs
  classical
  rw [runAdaptiveKNNFrom]
  split_ifs with hterm
  · exact hbase s hterm hs
  · exact runAdaptiveKNNFrom_induction m d Y α hα hk hkhn P hbase hstep
      (knnStep m d Y α hk hkhn s) (hstep s hterm hs)
termination_by s => knnPotential m s
decreasing_by exact knnPotential_knnStep_lt m d Y α hα hk hkhn s hterm

/-- Upon termination, `runAdaptiveKNNFrom` satisfies `termCond`. -/
theorem runAdaptiveKNNFrom_term {n : ℕ} (m : ℕ) (d : Fin n → ℝ) (Y : Fin n → ℕ → ℝ)
    (α : ℕ → ℝ) (hα : ∀ u, 0 ≤ α u) {k h : ℕ} (hk : 1 ≤ k) (hkhn : k + h < n) (s : KNNState n) :
    let sf := runAdaptiveKNNFrom m d Y α hα hk hkhn s
    termCond (effEmpiricalDist m d Y sf.counts) (fun i ↦ effAlpha m α (sf.counts i)) hk hkhn := by
  classical
  dsimp only
  rw [runAdaptiveKNNFrom]
  split_ifs with hterm
  · exact hterm
  · exact runAdaptiveKNNFrom_term m d Y α hα hk hkhn (knnStep m d Y α hk hkhn s)
termination_by knnPotential m s
decreasing_by exact knnPotential_knnStep_lt m d Y α hα hk hkhn s hterm

/-- `runAdaptiveKNN` always satisfies `termCond` at termination. -/
theorem runAdaptiveKNN_term {n : ℕ} (m : ℕ) (d : Fin n → ℝ) (Y : Fin n → ℕ → ℝ)
    (α : ℕ → ℝ) (hα : ∀ u, 0 ≤ α u) {k h : ℕ} (hk : 1 ≤ k) (hkhn : k + h < n) :
    let sf := runAdaptiveKNN m d Y α hα hk hkhn
    termCond (effEmpiricalDist m d Y sf.counts) (fun i ↦ effAlpha m α (sf.counts i)) hk hkhn :=
  runAdaptiveKNNFrom_term m d Y α hα hk hkhn (knnInit n)

/-- `adaptiveKNNOutput` always has cardinality `k + h`. -/
theorem adaptiveKNNOutput_card {n : ℕ} (m : ℕ) (d : Fin n → ℝ) (Y : Fin n → ℕ → ℝ)
    (α : ℕ → ℝ) (hα : ∀ u, 0 ≤ α u) {k h : ℕ} (hk : 1 ≤ k) (hkhn : k + h < n) :
    (adaptiveKNNOutput m d Y α hα hk hkhn).card = k + h :=
  hatS_card _ hkhn.le

/-- Invariant: every arm's sample count stays in `[1, m]` when `1 ≤ m`. -/
theorem runAdaptiveKNN_counts_bounds {n : ℕ} {m : ℕ} (hm : 1 ≤ m) (d : Fin n → ℝ)
    (Y : Fin n → ℕ → ℝ) (α : ℕ → ℝ) (hα : ∀ u, 0 ≤ α u) {k h : ℕ} (hk : 1 ≤ k) (hkhn : k + h < n) :
    ∀ i : Fin n, 1 ≤ (runAdaptiveKNN m d Y α hα hk hkhn).counts i ∧
      (runAdaptiveKNN m d Y α hα hk hkhn).counts i ≤ m := by
  refine runAdaptiveKNNFrom_induction m d Y α hα hk hkhn
    (fun s ↦ ∀ i, 1 ≤ s.counts i ∧ s.counts i ≤ m) (fun _ _ hp ↦ hp) (fun s _ hs i ↦ ?_)
    (knnInit n) (fun _ ↦ ⟨le_rfl, hm⟩)
  dsimp only [knnStep, knnUpdateCount]
  have ⟨h1, h2⟩ := hs i
  split_ifs <;> omega

/-- Exact cumulative coordinate evaluation cost for a single arm with counter `u` (`1 ≤ u ≤ m`,
`2 ≤ m`): `u - 1` incremental samples plus `m` exact coordinate evaluations once `u = m`. -/
private def armEvalCost (m u : ℕ) : ℕ :=
  (u - 1) + if u = m then m else 0

private theorem armEvalCost_knnUpdateCount {m u : ℕ} (hm : 2 ≤ m) (hu1 : 1 ≤ u) :
    armEvalCost m (knnUpdateCount m u) = armEvalCost m u + knnUpdateCost m u := by
  unfold armEvalCost knnUpdateCount knnUpdateCost
  split_ifs <;> omega

private theorem armEvalCost_le_three_mul {m u : ℕ} (hm : 2 ≤ m) :
    armEvalCost m u ≤ 3 * (u - 1) := by
  unfold armEvalCost
  split_ifs <;> omega

/-- General accounting bound for Algorithm 1: total coordinate evaluations satisfy
`coordEvals ≤ n + 6 * iters` for every `m ≥ 1`. -/
theorem runAdaptiveKNN_coordEvals_le {n : ℕ} {m : ℕ} (hm : 1 ≤ m) (d : Fin n → ℝ)
    (Y : Fin n → ℕ → ℝ) (α : ℕ → ℝ) (hα : ∀ u, 0 ≤ α u) {k h : ℕ} (hk : 1 ≤ k) (hkhn : k + h < n) :
    (runAdaptiveKNN m d Y α hα hk hkhn).coordEvals ≤
      n + 6 * (runAdaptiveKNN m d Y α hα hk hkhn).iters := by
  classical
  rcases Nat.eq_or_lt_of_le hm with rfl | hm2
  · have hterm0 : termCond (effEmpiricalDist 1 d Y (knnInit n).counts)
        (fun i ↦ effAlpha 1 α ((knnInit n).counts i)) hk hkhn :=
      termCond_of_alpha_zero hk hkhn (fun i ↦ effAlpha_nonneg hα _)
        (effAlpha_of_ge α le_rfl) (effAlpha_of_ge α le_rfl)
    have hrun : runAdaptiveKNN 1 d Y α hα hk hkhn = knnInit n := by
      unfold runAdaptiveKNN
      rw [runAdaptiveKNNFrom, dite_eq_left hterm0]
    rw [hrun]
    simp [knnInit]
  · have hinv : ∀ s,
        ((∀ i, 1 ≤ s.counts i ∧ s.counts i ≤ m) ∧
          s.coordEvals = n + ∑ i : Fin n, armEvalCost m (s.counts i) ∧
          ∑ i : Fin n, (s.counts i - 1) ≤ 2 * s.iters) →
        ((∀ i, 1 ≤ (runAdaptiveKNNFrom m d Y α hα hk hkhn s).counts i ∧
          (runAdaptiveKNNFrom m d Y α hα hk hkhn s).counts i ≤ m) ∧
          (runAdaptiveKNNFrom m d Y α hα hk hkhn s).coordEvals =
            n + ∑ i : Fin n, armEvalCost m ((runAdaptiveKNNFrom m d Y α hα hk hkhn s).counts i) ∧
          ∑ i : Fin n, ((runAdaptiveKNNFrom m d Y α hα hk hkhn s).counts i - 1) ≤
            2 * (runAdaptiveKNNFrom m d Y α hα hk hkhn s).iters) := by
      refine runAdaptiveKNNFrom_induction m d Y α hα hk hkhn _ (fun _ _ hp ↦ hp) ?_
      intro s _ ⟨hbnd, heval, hsum⟩
      set dhat := effEmpiricalDist m d Y s.counts
      set a := fun i ↦ effAlpha m α (s.counts i)
      set q1 := indexQ1 dhat a hk (by omega)
      set b2 := indexB2 dhat a hkhn
      have hne : q1 ≠ b2 := indexQ1_ne_indexB2 dhat a hk hkhn
      refine ⟨fun i ↦ ?_, ?_, ?_⟩
      · dsimp only [knnStep, knnUpdateCount]
        have ⟨h1, h2⟩ := hbnd i
        split_ifs <;> omega
      · change s.coordEvals + knnUpdateCost m (s.counts q1) + knnUpdateCost m (s.counts b2) =
          n + ∑ i : Fin n, armEvalCost m
            (if i = q1 ∨ i = b2 then knnUpdateCount m (s.counts i) else s.counts i)
        have hpt : ∀ i : Fin n,
            armEvalCost m (if i = q1 ∨ i = b2 then knnUpdateCount m (s.counts i) else s.counts i) =
              armEvalCost m (s.counts i) +
                (if i = q1 then knnUpdateCost m (s.counts q1) else 0) +
                (if i = b2 then knnUpdateCost m (s.counts b2) else 0) := by
          intro i
          by_cases hi1 : i = q1
          · subst hi1
            have hi2 : q1 ≠ b2 := hne
            simp only [true_or, ↓reduceIte, hi2, add_zero]
            exact armEvalCost_knnUpdateCount hm2 (hbnd q1).1
          · by_cases hi2 : i = b2
            · subst hi2
              simp only [hi1, or_true, ↓reduceIte, add_zero]
              exact armEvalCost_knnUpdateCount hm2 (hbnd b2).1
            · simp [hi1, hi2]
        simp_rw [hpt]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
        simp only [mem_univ, ↓reduceIte]
        omega
      · change ∑ i : Fin n,
            ((if i = q1 ∨ i = b2 then knnUpdateCount m (s.counts i) else s.counts i) - 1) ≤
          2 * (s.iters + 1)
        have hpt : ∀ i : Fin n,
            ((if i = q1 ∨ i = b2 then knnUpdateCount m (s.counts i) else s.counts i) - 1) ≤
              (s.counts i - 1) + (if i = q1 then 1 else 0) + (if i = b2 then 1 else 0) := by
          intro i
          unfold knnUpdateCount
          have ⟨h1, h2⟩ := hbnd i
          split_ifs <;> omega
        calc ∑ i : Fin n,
              ((if i = q1 ∨ i = b2 then knnUpdateCount m (s.counts i) else s.counts i) - 1)
            ≤ ∑ i : Fin n,
                ((s.counts i - 1) + (if i = q1 then 1 else 0) + (if i = b2 then 1 else 0)) :=
              Finset.sum_le_sum fun i _ ↦ hpt i
          _ = (∑ i : Fin n, (s.counts i - 1)) + 1 + 1 := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
                Finset.sum_ite_eq']
              simp
          _ ≤ 2 * (s.iters + 1) := by omega
    have hinit : (∀ i : Fin n, 1 ≤ (knnInit n).counts i ∧ (knnInit n).counts i ≤ m) ∧
        (knnInit n).coordEvals = n + ∑ i : Fin n, armEvalCost m ((knnInit n).counts i) ∧
        ∑ i : Fin n, ((knnInit n).counts i - 1) ≤ 2 * (knnInit n).iters := by
      refine ⟨fun _ ↦ ⟨le_rfl, hm⟩, ?_, by simp [knnInit]⟩
      have h0 : armEvalCost m 1 = 0 := by unfold armEvalCost; split_ifs <;> omega
      simp [knnInit, h0]
    obtain ⟨_, heval, hsum⟩ := hinv (knnInit n) hinit
    rw [show runAdaptiveKNN m d Y α hα hk hkhn = runAdaptiveKNNFrom m d Y α hα hk hkhn (knnInit n)
      from rfl, heval]
    have hle : ∑ i : Fin n,
          armEvalCost m ((runAdaptiveKNNFrom m d Y α hα hk hkhn (knnInit n)).counts i) ≤
        3 * ∑ i : Fin n, ((runAdaptiveKNNFrom m d Y α hα hk hkhn (knnInit n)).counts i - 1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ armEvalCost_le_three_mul hm2
    omega

/-- Loop-iteration bound for Algorithm 1: if at every non-terminating state `s`
(with `1 ≤ counts ≤ m`) at least one of the two selected arms `q_1, b_2` has
`counts ℓ < min (B ℓ) m`, then the total number of loop iterations satisfies
`iters ≤ ∑ i, min (B i) m`. -/
theorem runAdaptiveKNN_iters_le_of_step_lt {n m : ℕ} (hm : 1 ≤ m) (d : Fin n → ℝ)
    (Y : Fin n → ℕ → ℝ) (α : ℕ → ℝ) (hα : ∀ u, 0 ≤ α u) {k h : ℕ} (hk : 1 ≤ k) (hkhn : k + h < n)
    (B : Fin n → ℕ)
    (hstep : ∀ s : KNNState n,
      (∀ i, 1 ≤ s.counts i ∧ s.counts i ≤ m) →
      ¬ termCond (effEmpiricalDist m d Y s.counts) (fun i ↦ effAlpha m α (s.counts i)) hk hkhn →
      let dhat := effEmpiricalDist m d Y s.counts
      let a := fun i ↦ effAlpha m α (s.counts i)
      s.counts (indexQ1 dhat a hk (by omega)) < min (B (indexQ1 dhat a hk (by omega))) m ∨
        s.counts (indexB2 dhat a hkhn) < min (B (indexB2 dhat a hkhn)) m) :
    (runAdaptiveKNN m d Y α hα hk hkhn).iters ≤ ∑ i : Fin n, min (B i) m := by
  have hinv : ∀ s,
      ((∀ i, 1 ≤ s.counts i ∧ s.counts i ≤ m) ∧
        s.iters ≤ ∑ i : Fin n, min (s.counts i) (min (B i) m)) →
      ((∀ i, 1 ≤ (runAdaptiveKNNFrom m d Y α hα hk hkhn s).counts i ∧
        (runAdaptiveKNNFrom m d Y α hα hk hkhn s).counts i ≤ m) ∧
        (runAdaptiveKNNFrom m d Y α hα hk hkhn s).iters ≤
          ∑ i : Fin n, min ((runAdaptiveKNNFrom m d Y α hα hk hkhn s).counts i) (min (B i) m)) := by
    refine runAdaptiveKNNFrom_induction m d Y α hα hk hkhn _ (fun _ _ hp ↦ hp) ?_
    intro s hnot ⟨hbnd, hiters⟩
    set dhat := effEmpiricalDist m d Y s.counts
    set a := fun i ↦ effAlpha m α (s.counts i)
    set q1 := indexQ1 dhat a hk (by omega)
    set b2 := indexB2 dhat a hkhn
    have hex : s.counts q1 < min (B q1) m ∨ s.counts b2 < min (B b2) m := hstep s hbnd hnot
    refine ⟨fun i ↦ ?_, ?_⟩
    · dsimp only [knnStep, knnUpdateCount]
      have ⟨h1, h2⟩ := hbnd i
      split_ifs <;> omega
    · change s.iters + 1 ≤ ∑ i : Fin n,
        min (if i = q1 ∨ i = b2 then knnUpdateCount m (s.counts i) else s.counts i) (min (B i) m)
      have hmono : ∀ i : Fin n,
          min (s.counts i) (min (B i) m) ≤
            min (if i = q1 ∨ i = b2 then knnUpdateCount m (s.counts i) else s.counts i)
              (min (B i) m) := by
        intro i
        unfold knnUpdateCount
        split_ifs <;> omega
      have hstrict :
          ∑ i : Fin n, min (s.counts i) (min (B i) m) <
            ∑ i : Fin n,
              min (if i = q1 ∨ i = b2 then knnUpdateCount m (s.counts i) else s.counts i)
                (min (B i) m) := by
        refine Finset.sum_lt_sum (fun i _ ↦ hmono i) ?_
        rcases hex with hq | hb
        · refine ⟨q1, mem_univ _, ?_⟩
          have hqm : s.counts q1 < m := lt_of_lt_of_le hq (min_le_right _ _)
          simp only [true_or, ↓reduceIte, knnUpdateCount, hqm]
          omega
        · refine ⟨b2, mem_univ _, ?_⟩
          have hbm : s.counts b2 < m := lt_of_lt_of_le hb (min_le_right _ _)
          simp only [or_true, ↓reduceIte, knnUpdateCount, hbm]
          omega
      omega
  have hinit : (∀ i : Fin n, 1 ≤ (knnInit n).counts i ∧ (knnInit n).counts i ≤ m) ∧
      (knnInit n).iters ≤ ∑ i : Fin n, min ((knnInit n).counts i) (min (B i) m) :=
    ⟨fun _ ↦ ⟨le_rfl, hm⟩, Nat.zero_le _⟩
  have hfin := (hinv (knnInit n) hinit).2
  exact hfin.trans (Finset.sum_le_sum fun i _ ↦ min_le_right _ _)

/-! ### 6. Good/Bad Events and Sample-Complexity Thresholds -/

/-- Anytime concentration event `E_α`: for every arm `i` and every sample count `u ≥ 1`,
`|d̂_i(u) - d_i| ≤ α(u)` (`eq:taubounded`, `main.tex:574-577`). -/
def EventAlpha {n : ℕ} (d : Fin n → ℝ) (Y : Fin n → ℕ → ℝ) (α : ℕ → ℝ) : Prop :=
  ∀ i : Fin n, ∀ u : ℕ, 1 ≤ u → |empiricalMean (Y i) u - d i| ≤ α u

/-- Characterization of `EventAlpha`. -/
theorem eventAlpha_iff {n : ℕ} {d : Fin n → ℝ} {Y : Fin n → ℕ → ℝ} {α : ℕ → ℝ} :
    EventAlpha d Y α ↔ ∀ i : Fin n, ∀ u : ℕ, 1 ≤ u → |empiricalMean (Y i) u - d i| ≤ α u := by
  rw [EventAlpha]

/-- On `EventAlpha`, every arm's effective distance estimate satisfies `|d̂_i - d_i| ≤ effAlpha`. -/
theorem abs_effEmpiricalDist_sub_le {n m : ℕ} {d : Fin n → ℝ} {Y : Fin n → ℕ → ℝ} {α : ℕ → ℝ}
    (hE : EventAlpha d Y α) {T : Fin n → ℕ} (hT : ∀ i, 1 ≤ T i) (i : Fin n) :
    |effEmpiricalDist m d Y T i - d i| ≤ effAlpha m α (T i) := by
  by_cases hlt : T i < m
  · rw [effEmpiricalDist_of_lt _ _ _ hlt, effAlpha_of_lt _ hlt]
    exact hE i (T i) (hT i)
  · rw [effEmpiricalDist_of_ge _ _ _ (not_lt.mp hlt), effAlpha_of_ge _ (not_lt.mp hlt),
      sub_self, abs_zero]

/-- Correctness on termination: if `|d̂_i - d_i| ≤ α_i` for all `i` and `termCond` holds,
then `hatS dhat k h` contains a valid `k`-nearest-neighbor set (`main.tex:588-593`). -/
theorem exists_knn_subset_hatS_of_termCond {n : ℕ} {d dhat α : Fin n → ℝ} {k h : ℕ}
    (hk : 1 ≤ k) (hkhn : k + h < n)
    (hconf : ∀ i : Fin n, |dhat i - d i| ≤ α i)
    (hterm : termCond dhat α hk hkhn) :
    ∃ S : Finset (Fin n), IsKNearestNeighbors d k S ∧ S ⊆ hatS dhat k h := by
  classical
  rw [termCond_iff] at hterm
  have hsep : ∀ i ∈ hatSClose dhat k, ∀ j ∈ hatSFar dhat k h, d i ≤ d j := by
    intro i hi j hj
    have h1 : d i ≤ dhat i + α i := by linarith [(abs_le.mp (hconf i)).1]
    have h2 : dhat i + α i ≤ dhat (indexQ1 dhat α hk (by omega)) +
        α (indexQ1 dhat α hk (by omega)) := le_indexQ1 dhat α hk (by omega) hi
    have h3 : dhat (indexQ2 dhat α hkhn) - α (indexQ2 dhat α hkhn) ≤ dhat j - α j :=
      indexQ2_le dhat α hkhn hj
    have h4 : dhat j - α j ≤ d j := by linarith [(abs_le.mp (hconf j)).2]
    linarith
  have hfar_ge : ∀ j ∈ hatSFar dhat k h, sortedDist d ⟨k - 1, by omega⟩ ≤ d j := by
    intro j hj
    by_contra hlt
    push Not at hlt
    have hsub : insert j (hatSClose dhat k) ⊆
        Finset.univ.filter (fun r : Fin n ↦ d r < sortedDist d ⟨k - 1, by omega⟩) := by
      intro r hr
      rw [mem_filter]
      refine ⟨mem_univ r, ?_⟩
      rcases Finset.mem_insert.mp hr with rfl | hrC
      · exact hlt
      · exact (hsep r hrC j hj).trans_lt hlt
    have hj_not : j ∉ hatSClose dhat k :=
      fun hmem ↦ Finset.disjoint_left.mp (disjoint_hatSClose_hatSFar dhat k h) hmem hj
    have hcard_lhs : (insert j (hatSClose dhat k)).card = k + 1 := by
      rw [Finset.card_insert_of_notMem hj_not, hatSClose_card dhat (by omega)]
    have hcard_rhs :
        (Finset.univ.filter fun r : Fin n ↦ d r < sortedDist d ⟨k - 1, by omega⟩).card ≤ k - 1 := by
      have hsub2 : (Finset.univ.filter fun r : Fin n ↦ d r < sortedDist d ⟨k - 1, by omega⟩) ⊆
          (Finset.univ.filter fun a : Fin n ↦ a.1 < k - 1).image (Tuple.sort d) := by
        intro r hr
        rw [mem_filter] at hr
        rw [mem_image]
        refine ⟨(Tuple.sort d).symm r, mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp⟩
        by_contra hge
        push Not at hge
        have hle : (⟨k - 1, by omega⟩ : Fin n) ≤ (Tuple.sort d).symm r :=
          Fin.le_def.mpr (by dsimp; omega)
        have hmono := monotone_sortedDist d hle
        rw [sortedDist_apply (a := (Tuple.sort d).symm r), Equiv.apply_symm_apply] at hmono
        linarith [hr.2]
      calc (Finset.univ.filter fun r : Fin n ↦ d r < sortedDist d ⟨k - 1, by omega⟩).card
          ≤ ((Finset.univ.filter fun a : Fin n ↦ a.1 < k - 1).image (Tuple.sort d)).card :=
            Finset.card_le_card hsub2
        _ = k - 1 := by
            rw [Finset.card_image_of_injective _ (Tuple.sort d).injective]
            exact card_filter_lt_fin (by omega)
    have hle := Finset.card_le_card hsub
    omega
  by_cases htie : ∃ j ∈ hatSFar dhat k h, d j = sortedDist d ⟨k - 1, by omega⟩
  · obtain ⟨j0, hj0F, hj0_eq⟩ := htie
    have hlt_sub : (Finset.univ.filter fun r : Fin n ↦ d r < sortedDist d ⟨k - 1, by omega⟩) ⊆
        hatS dhat k h := by
      intro r hr
      rw [hatS_eq_sdiff_hatSFar, mem_sdiff]
      refine ⟨mem_univ r, fun hrF ↦ ?_⟩
      linarith [(mem_filter.mp hr).2, hfar_ge r hrF]
    have hle_sub : hatSClose dhat k ⊆
        (hatS dhat k h).filter (fun r ↦ d r ≤ sortedDist d ⟨k - 1, by omega⟩) := by
      intro r hr
      rw [mem_filter]
      refine ⟨?_, ?_⟩
      · rw [hatS_eq_union]; exact mem_union_left _ hr
      · linarith [hsep r hr j0 hj0F, hj0_eq]
    have hcard_le :
        k ≤ ((hatS dhat k h).filter fun r ↦ d r ≤ sortedDist d ⟨k - 1, by omega⟩).card :=
      calc k = (hatSClose dhat k).card := (hatSClose_card dhat (by omega)).symm
        _ ≤ ((hatS dhat k h).filter fun r ↦ d r ≤ sortedDist d ⟨k - 1, by omega⟩).card :=
            Finset.card_le_card hle_sub
    set A := Finset.univ.filter fun r : Fin n ↦ d r < sortedDist d ⟨k - 1, by omega⟩
    set B := (hatS dhat k h).filter fun r ↦ d r = sortedDist d ⟨k - 1, by omega⟩
    have hAB_disj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro r hrA hrB
      linarith [(mem_filter.mp hrA).2, (mem_filter.mp hrB).2]
    have hAB_union :
        A ∪ B = (hatS dhat k h).filter (fun r ↦ d r ≤ sortedDist d ⟨k - 1, by omega⟩) := by
      ext r
      simp only [A, B, mem_union, mem_filter, mem_univ, true_and]
      constructor
      · rintro (hr | ⟨hrS, hreq⟩)
        · exact ⟨hlt_sub (mem_filter.mpr ⟨mem_univ r, hr⟩), hr.le⟩
        · exact ⟨hrS, hreq.le⟩
      · rintro ⟨hrS, hrle⟩
        rcases lt_or_eq_of_le hrle with hlt | heq
        · exact Or.inl hlt
        · exact Or.inr ⟨hrS, heq⟩
    have hA_le : A.card ≤ k := by
      have hsub2 : A ⊆ (Finset.univ.filter fun a : Fin n ↦ a.1 < k - 1).image (Tuple.sort d) := by
        intro r hr
        rw [mem_filter] at hr
        rw [mem_image]
        refine ⟨(Tuple.sort d).symm r, mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp⟩
        by_contra hge
        push Not at hge
        have hle : (⟨k - 1, by omega⟩ : Fin n) ≤ (Tuple.sort d).symm r :=
          Fin.le_def.mpr (by dsimp; omega)
        have hmono := monotone_sortedDist d hle
        rw [sortedDist_apply (a := (Tuple.sort d).symm r), Equiv.apply_symm_apply] at hmono
        linarith [hr.2]
      calc A.card ≤ ((Finset.univ.filter fun a : Fin n ↦ a.1 < k - 1).image (Tuple.sort d)).card :=
            Finset.card_le_card hsub2
        _ = k - 1 := by
            rw [Finset.card_image_of_injective _ (Tuple.sort d).injective]
            exact card_filter_lt_fin (by omega)
        _ ≤ k := Nat.sub_le k 1
    have hB_ge : k - A.card ≤ B.card := by
      rw [← hAB_union, Finset.card_union_of_disjoint hAB_disj] at hcard_le
      omega
    obtain ⟨B', hB'sub, hB'card⟩ := Finset.exists_subset_card_eq hB_ge
    refine ⟨A ∪ B', ⟨?_, ?_⟩, ?_⟩
    · rw [Finset.card_union_of_disjoint (hAB_disj.mono_right hB'sub), hB'card]
      omega
    · intro i hi j hj
      have hi_le : d i ≤ sortedDist d ⟨k - 1, by omega⟩ := by
        rcases Finset.mem_union.mp hi with hiA | hiB'
        · exact (mem_filter.mp hiA).2.le
        · exact (mem_filter.mp (hB'sub hiB')).2.le
      have hj_ge : sortedDist d ⟨k - 1, by omega⟩ ≤ d j := by
        by_contra hlt
        push Not at hlt
        exact hj (Finset.mem_union_left B' (mem_filter.mpr ⟨mem_univ j, hlt⟩))
      exact hi_le.trans hj_ge
    · refine Finset.union_subset hlt_sub (hB'sub.trans (Finset.filter_subset _ _))
  · push Not at htie
    refine ⟨canonicalKNNSet d k, isKNearestNeighbors_canonicalKNNSet d (by omega), ?_⟩
    intro r hr
    rw [hatS_eq_sdiff_hatSFar, mem_sdiff]
    refine ⟨mem_univ r, fun hrF ↦ ?_⟩
    rw [mem_canonicalKNNSet_iff] at hr
    have hr_le : d r ≤ sortedDist d ⟨k - 1, by omega⟩ := by
      have hle : (Tuple.sort d).symm r ≤ ⟨k - 1, by omega⟩ := Fin.le_def.mpr (by dsimp; omega)
      have hm := monotone_sortedDist d hle
      rwa [sortedDist_apply, Equiv.apply_symm_apply] at hm
    have hr_ge := hfar_ge r hrF
    exact htie r hrF (le_antisymm hr_le hr_ge)

/-- Corollary: on `EventAlpha`, Algorithm 1 returns a subset of size `k + h` containing a valid
`k`-nearest-neighbor set (`main.tex:588-593`). -/
theorem runAdaptiveKNN_correct_of_eventAlpha {n m : ℕ} (hm : 1 ≤ m) (d : Fin n → ℝ)
    (Y : Fin n → ℕ → ℝ) (α : ℕ → ℝ) (hα : ∀ u, 0 ≤ α u) {k h : ℕ} (hk : 1 ≤ k) (hkhn : k + h < n)
    (hE : EventAlpha d Y α) :
    ∃ S : Finset (Fin n), IsKNearestNeighbors d k S ∧
      S ⊆ adaptiveKNNOutput m d Y α hα hk hkhn := by
  have hT : ∀ i, 1 ≤ (runAdaptiveKNN m d Y α hα hk hkhn).counts i :=
    fun i ↦ (runAdaptiveKNN_counts_bounds hm d Y α hα hk hkhn i).1
  exact exists_knn_subset_hatS_of_termCond hk hkhn
    (fun i ↦ abs_effEmpiricalDist_sub_le hE hT i)
    (runAdaptiveKNN_term m d Y α hα hk hkhn)

/-- Midpoint `γ = (d_(k) + d_(k+1+h)) / 2` (`main.tex:595`). -/
noncomputable def gammaMid {n : ℕ} (d : Fin n → ℝ) {k h : ℕ} (hk : 1 ≤ k) (hkhn : k + h < n) :
    ℝ :=
  (sortedDist d ⟨k - 1, by omega⟩ + sortedDist d ⟨k + h, hkhn⟩) / 2

/-- Formula for `gammaMid`. -/
theorem gammaMid_eq {n : ℕ} (d : Fin n → ℝ) {k h : ℕ} (hk : 1 ≤ k) (hkhn : k + h < n) :
    gammaMid d hk hkhn = (sortedDist d ⟨k - 1, by omega⟩ + sortedDist d ⟨k + h, hkhn⟩) / 2 := by
  rw [gammaMid]

/-- Per-arm bad event `E_bad(i)` relative to the sorted order of `d` (`main.tex:597-603`). -/
noncomputable def IsBadArm {n : ℕ} (d dhat α : Fin n → ℝ) {k h : ℕ}
    (hk : 1 ≤ k) (hkhn : k + h < n) (i : Fin n) : Prop :=
  let r := ((Tuple.sort d).symm i).1
  if r < k then
    dhat i > gammaMid d hk hkhn - 3 * α i
  else if k + h ≤ r then
    dhat i < gammaMid d hk hkhn + 3 * α i
  else
    α i > (sortedDist d ⟨k + h, hkhn⟩ - sortedDist d ⟨k - 1, by omega⟩) / 4

/-- Characterization of `IsBadArm` for close arms (`rank < k`). -/
theorem isBadArm_of_rank_lt {n : ℕ} {d dhat α : Fin n → ℝ} {k h : ℕ}
    (hk : 1 ≤ k) (hkhn : k + h < n) {i : Fin n} (hi : ((Tuple.sort d).symm i).1 < k) :
    IsBadArm d dhat α hk hkhn i ↔ dhat i > gammaMid d hk hkhn - 3 * α i := by
  simp [IsBadArm, hi]

/-- Characterization of `IsBadArm` for far arms (`k + h ≤ rank`). -/
theorem isBadArm_of_rank_ge {n : ℕ} {d dhat α : Fin n → ℝ} {k h : ℕ}
    (hk : 1 ≤ k) (hkhn : k + h < n) {i : Fin n} (hi : k + h ≤ ((Tuple.sort d).symm i).1) :
    IsBadArm d dhat α hk hkhn i ↔ dhat i < gammaMid d hk hkhn + 3 * α i := by
  have hnot : ¬ ((Tuple.sort d).symm i).1 < k := by omega
  simp [IsBadArm, hnot, hi]

/-- Characterization of `IsBadArm` for middle arms (`k ≤ rank < k + h`). -/
theorem isBadArm_of_rank_mid {n : ℕ} {d dhat α : Fin n → ℝ} {k h : ℕ}
    (hk : 1 ≤ k) (hkhn : k + h < n) {i : Fin n}
    (h1 : k ≤ ((Tuple.sort d).symm i).1) (h2 : ((Tuple.sort d).symm i).1 < k + h) :
    IsBadArm d dhat α hk hkhn i ↔
      α i > (sortedDist d ⟨k + h, hkhn⟩ - sortedDist d ⟨k - 1, by omega⟩) / 4 := by
  have hnot1 : ¬ ((Tuple.sort d).symm i).1 < k := by omega
  have hnot2 : ¬ k + h ≤ ((Tuple.sort d).symm i).1 := by omega
  simp [IsBadArm, hnot1, hnot2]

/-- Per-arm gap `Δ_i` (`main.tex:613-623`). -/
noncomputable def armGap {n : ℕ} (d : Fin n → ℝ) {k h : ℕ} (hk : 1 ≤ k) (hkhn : k + h < n)
    (i : Fin n) : ℝ :=
  let r := ((Tuple.sort d).symm i).1
  if r < k then
    sortedDist d ⟨k + h, hkhn⟩ - d i
  else if k + h ≤ r then
    d i - sortedDist d ⟨k - 1, by omega⟩
  else
    sortedDist d ⟨k + h, hkhn⟩ - sortedDist d ⟨k - 1, by omega⟩

/-- `armGap` for close arms (`rank < k`). -/
theorem armGap_of_rank_lt {n : ℕ} {d : Fin n → ℝ} {k h : ℕ} (hk : 1 ≤ k) (hkhn : k + h < n)
    {i : Fin n} (hi : ((Tuple.sort d).symm i).1 < k) :
    armGap d hk hkhn i = sortedDist d ⟨k + h, hkhn⟩ - d i := by
  simp [armGap, hi]

/-- `armGap` for far arms (`k + h ≤ rank`). -/
theorem armGap_of_rank_ge {n : ℕ} {d : Fin n → ℝ} {k h : ℕ} (hk : 1 ≤ k) (hkhn : k + h < n)
    {i : Fin n} (hi : k + h ≤ ((Tuple.sort d).symm i).1) :
    armGap d hk hkhn i = d i - sortedDist d ⟨k - 1, by omega⟩ := by
  have hnot : ¬ ((Tuple.sort d).symm i).1 < k := by omega
  simp [armGap, hnot, hi]

/-- `armGap` for middle arms (`k ≤ rank < k + h`). -/
theorem armGap_of_rank_mid {n : ℕ} {d : Fin n → ℝ} {k h : ℕ} (hk : 1 ≤ k) (hkhn : k + h < n)
    {i : Fin n} (h1 : k ≤ ((Tuple.sort d).symm i).1) (h2 : ((Tuple.sort d).symm i).1 < k + h) :
    armGap d hk hkhn i = sortedDist d ⟨k + h, hkhn⟩ - sortedDist d ⟨k - 1, by omega⟩ := by
  have hnot1 : ¬ ((Tuple.sort d).symm i).1 < k := by omega
  have hnot2 : ¬ k + h ≤ ((Tuple.sort d).symm i).1 := by omega
  simp [armGap, hnot1, hnot2]

/-- Every `armGap` is nonnegative. -/
theorem armGap_nonneg {n : ℕ} (d : Fin n → ℝ) {k h : ℕ} (hk : 1 ≤ k) (hkhn : k + h < n)
    (i : Fin n) : 0 ≤ armGap d hk hkhn i := by
  by_cases h1 : ((Tuple.sort d).symm i).1 < k
  · rw [armGap_of_rank_lt hk hkhn h1]
    have hle : (Tuple.sort d).symm i ≤ ⟨k + h, hkhn⟩ := Fin.le_def.mpr (by dsimp; omega)
    have hmono := monotone_sortedDist d hle
    rw [sortedDist_apply, Equiv.apply_symm_apply] at hmono
    linarith
  · by_cases h2 : k + h ≤ ((Tuple.sort d).symm i).1
    · rw [armGap_of_rank_ge hk hkhn h2]
      have hle : (⟨k - 1, by omega⟩ : Fin n) ≤ (Tuple.sort d).symm i :=
        Fin.le_def.mpr (by dsimp; omega)
      have hmono := monotone_sortedDist d hle
      rw [sortedDist_apply (a := (Tuple.sort d).symm i), Equiv.apply_symm_apply] at hmono
      linarith
    · rw [armGap_of_rank_mid hk hkhn (by omega) (by omega)]
      have hle : (⟨k - 1, by omega⟩ : Fin n) ≤ ⟨k + h, hkhn⟩ := Fin.le_def.mpr (by dsimp; omega)
      linarith [monotone_sortedDist d hle]

/-- Every `armGap` is at most `1` when all distances lie in `[0, 1]`. -/
theorem armGap_le_one {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, d i ∈ Set.Icc (0 : ℝ) 1)
    {k h : ℕ} (hk : 1 ≤ k) (hkhn : k + h < n) (i : Fin n) : armGap d hk hkhn i ≤ 1 := by
  have hsd : ∀ a : Fin n, sortedDist d a ∈ Set.Icc (0 : ℝ) 1 := fun a ↦ hd (Tuple.sort d a)
  by_cases h1 : ((Tuple.sort d).symm i).1 < k
  · rw [armGap_of_rank_lt hk hkhn h1]
    linarith [(hsd ⟨k + h, hkhn⟩).2, (hd i).1]
  · by_cases h2 : k + h ≤ ((Tuple.sort d).symm i).1
    · rw [armGap_of_rank_ge hk hkhn h2]
      linarith [(hd i).2, (hsd ⟨k - 1, by omega⟩).1]
    · rw [armGap_of_rank_mid hk hkhn (by omega) (by omega)]
      linarith [(hsd ⟨k + h, hkhn⟩).2, (hsd ⟨k - 1, by omega⟩).1]

/-- Smallest positive integer `u ≥ 1` such that `α(u) ≤ Δ / 8` (`main.tex:624-629`). -/
noncomputable def tildeT (α : ℕ → ℝ) (Δ : ℝ) : ℕ := by
  classical
  exact if h : ∃ u : ℕ, 1 ≤ u ∧ α u ≤ Δ / 8 then Nat.find h else 0

/-- Capped sample threshold `min(T̃_i, m)` defined directly as the smallest `u ≥ 1` with
`effAlpha m α u ≤ Δ / 8`, which always exists and lies in `[1, m]` for `1 ≤ m` and `0 ≤ Δ`. -/
noncomputable def cappedTildeT (m : ℕ) (α : ℕ → ℝ) (Δ : ℝ) : ℕ := by
  classical
  exact if h : ∃ u : ℕ, 1 ≤ u ∧ effAlpha m α u ≤ Δ / 8 then Nat.find h else m

/-- `cappedTildeT` is at most `m` when `1 ≤ m` and `0 ≤ Δ`. -/
theorem cappedTildeT_le_m {m : ℕ} (hm : 1 ≤ m) (α : ℕ → ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    cappedTildeT m α Δ ≤ m := by
  classical
  have hex : ∃ u : ℕ, 1 ≤ u ∧ effAlpha m α u ≤ Δ / 8 :=
    ⟨m, hm, by rw [effAlpha_of_ge α le_rfl]; linarith⟩
  rw [cappedTildeT, dite_eq_left hex]
  exact Nat.find_min' hex ⟨hm, by rw [effAlpha_of_ge α le_rfl]; linarith⟩

/-- `cappedTildeT` satisfies `1 ≤ cappedTildeT` and `effAlpha m α (cappedTildeT) ≤ Δ / 8`. -/
theorem cappedTildeT_spec {m : ℕ} (hm : 1 ≤ m) (α : ℕ → ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    1 ≤ cappedTildeT m α Δ ∧ effAlpha m α (cappedTildeT m α Δ) ≤ Δ / 8 := by
  classical
  have hex : ∃ u : ℕ, 1 ≤ u ∧ effAlpha m α u ≤ Δ / 8 :=
    ⟨m, hm, by rw [effAlpha_of_ge α le_rfl]; linarith⟩
  rw [cappedTildeT, dite_eq_left hex]
  exact Nat.find_spec hex

/-- If `1 ≤ u` and `α u ≤ Δ / 8`, then `tildeT α Δ ≤ u`. -/
theorem tildeT_le_of_le {α : ℕ → ℝ} {Δ : ℝ} {u : ℕ} (hu : 1 ≤ u) (hαu : α u ≤ Δ / 8) :
    tildeT α Δ ≤ u := by
  classical
  have hex : ∃ v : ℕ, 1 ≤ v ∧ α v ≤ Δ / 8 := ⟨u, hu, hαu⟩
  rw [tildeT, dite_eq_left hex]
  exact Nat.find_min' hex ⟨hu, hαu⟩

/-- If `1 ≤ u` and `α u ≤ Δ / 8` (with `1 ≤ m`, `0 ≤ Δ`), then `cappedTildeT m α Δ ≤ min u m`. -/
theorem cappedTildeT_le_min {m : ℕ} (hm : 1 ≤ m) {α : ℕ → ℝ} {Δ : ℝ} (hΔ : 0 ≤ Δ) {u : ℕ}
    (hu : 1 ≤ u) (hαu : α u ≤ Δ / 8) :
    cappedTildeT m α Δ ≤ min u m := by
  classical
  refine le_min ?_ (cappedTildeT_le_m hm α hΔ)
  have hex : ∃ v : ℕ, 1 ≤ v ∧ effAlpha m α v ≤ Δ / 8 :=
    ⟨m, hm, by rw [effAlpha_of_ge α le_rfl]; linarith⟩
  rw [cappedTildeT, dite_eq_left hex]
  by_cases hum : u < m
  · exact Nat.find_min' hex ⟨hu, by rwa [effAlpha_of_lt α hum]⟩
  · exact (Nat.find_min' hex ⟨hm, by rw [effAlpha_of_ge α le_rfl]; linarith⟩).trans (not_lt.mp hum)

/-- Exact lower-bound expression `N_low(x, X, h)` from Theorem 2 (`thm:necessity`,
`main.tex:520-528`), defined using sorted normalized squared distances `d_(1) ≤ ... ≤ d_(n)`. -/
noncomputable def lowerComplexityBound {n m : ℕ} (x : EuclideanSpace ℝ (Fin m))
    (X : Fin n → EuclideanSpace ℝ (Fin m)) (k h : ℕ) (hk : h < k) (hkhn : k + h < n)
    (δ : ℝ) : ℝ :=
  let d := sortedDist (datasetDist x X)
  let dLow := d ⟨k - h - 1, by omega⟩
  let dHigh := d ⟨k + h, hkhn⟩
  let c' := Real.log (1 / (2 * δ)) * min (dLow * (1 - dLow)) (dHigh * (1 - dHigh))
  c' *
    ((∑ i ∈ Finset.univ.filter fun a : Fin n ↦ a.1 < k - h, ((d i - dHigh) ^ 2)⁻¹) +
     (∑ i ∈ Finset.univ.filter fun a : Fin n ↦ k + h ≤ a.1, ((dLow - d i) ^ 2)⁻¹))

/-- Formula for `lowerComplexityBound`. -/
theorem lowerComplexityBound_eq {n m : ℕ} (x : EuclideanSpace ℝ (Fin m))
    (X : Fin n → EuclideanSpace ℝ (Fin m)) (k h : ℕ) (hk : h < k) (hkhn : k + h < n)
    (δ : ℝ) :
    lowerComplexityBound x X k h hk hkhn δ =
      let d := sortedDist (datasetDist x X)
      let dLow := d ⟨k - h - 1, by omega⟩
      let dHigh := d ⟨k + h, hkhn⟩
      (Real.log (1 / (2 * δ)) * min (dLow * (1 - dLow)) (dHigh * (1 - dHigh))) *
        ((∑ i ∈ Finset.univ.filter fun a : Fin n ↦ a.1 < k - h, ((d i - dHigh) ^ 2)⁻¹) +
         (∑ i ∈ Finset.univ.filter fun a : Fin n ↦ k + h ≤ a.1, ((dLow - d i) ^ 2)⁻¹)) := by
  rw [lowerComplexityBound]

end Papers.arxiv_1902_09465

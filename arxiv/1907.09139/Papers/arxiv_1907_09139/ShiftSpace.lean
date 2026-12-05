module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shrihari Sridharan, Sharvari Neetin
   Tikekar, "A Laplacian on the Full Shift Space", arXiv:1907.09139v5 (updated 2021-05-25),
   https://arxiv.org/abs/1907.09139. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Topology.Instances.CantorSpace
public import TauCeti.Topology.Perfect

import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# The One-Sided Full Shift Space, Bernoulli Measure, and m-Relations

This module formalizes Sections 1 and 2 of Sridharan and Tikekar, *A Laplacian on the Full Shift
Space* (`arXiv:1907.09139v5`, updated 2021-05-25):

1. **Shift space and metric**: `ShiftSpace N := ℕ → Fin N` with the 1-indexed first-disagreement
   function `rho`, the metric `shiftDist x y = 2 ^ (-rho x y)` (inducing the product topology),
   the shift map `shift`, and its contractive inverse branches `invShift` and `wordShift`.
2. **Topological properties and Bernoulli measure**: compactness, total disconnectedness,
   perfection for `2 ≤ N`, and the equidistributed Bernoulli probability measure
   `bernoulliMeasure N` assigning `N ^ (-m)` to length-`m` cylinder sets.
3. **Finite approximations, m-relations, and deleted neighbourhoods**: the nested finite sets
   `VSet N m` (cardinality `N ^ (m + 1)`), their dense countable null union `VStar N`, the
   equivalence relation `mRel m`, the deleted neighbourhood `delNbhd N m p` (cardinality `N - 1`),
   its interior part `newDelNbhd N m p` (cardinality `N - 2`), birth levels `birthLevel N p`,
   and connecting chains from `VSet N 0` to `VSet N m`.

## Main declarations

- `Papers.arxiv_1907_09139.ShiftSpace`, `rho`, `shiftDist`, `shiftMetricSpace`.
- `Papers.arxiv_1907_09139.shift`, `invShift`, `wordShift`.
- `Papers.arxiv_1907_09139.bernoulliMeasure`, `bernoulliMeasure_cylinder`.
- `Papers.arxiv_1907_09139.VSet`, `VNew`, `VStar`, `mRel`, `mClass`, `delNbhd`, `newDelNbhd`.
- `Papers.arxiv_1907_09139.mParent`, `birthLevel`, `diffIndices`, `chainPoint`.

## Source correspondence

- Compiled source: `main.tex` (`arXiv:1907.09139v5`, Sections 1 and 2: Definition 2.1,
  Remarks 2.2–2.5).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1907_09139

/-! ### Full Shift Space, Metric, and Inverse Branches -/

/-- The one-sided full shift space `Σ_N^+ = (Fin N)^ℕ` on `N` symbols. -/
abbrev ShiftSpace (N : ℕ) := ℕ → Fin N

section MetricAndShift

variable {N : ℕ}

/-- The 1-indexed first position where `x` and `y` differ, taking `⊤` when `x = y`. -/
noncomputable def rho (x y : ShiftSpace N) : ℕ∞ := by
  classical exact if x = y then ⊤ else ((PiNat.firstDiff x y + 1 : ℕ) : ℕ∞)

/-- Definitional unfolding of `rho`. -/
theorem rho_def (x y : ShiftSpace N) :
    rho x y = by classical exact if x = y then ⊤ else ((PiNat.firstDiff x y + 1 : ℕ) : ℕ∞) :=
  rfl

@[simp, grind =]
theorem rho_self (x : ShiftSpace N) : rho x x = ⊤ := by
  classical simp [rho_def]

/-- Evaluation of `rho` on distinct points. -/
theorem rho_of_ne {x y : ShiftSpace N} (h : x ≠ y) :
    rho x y = ((PiNat.firstDiff x y + 1 : ℕ) : ℕ∞) := by
  classical simp [rho_def, h]

/-- Symmetry of `rho`. -/
theorem rho_comm (x y : ShiftSpace N) : rho x y = rho y x := by
  rcases eq_or_ne x y with rfl | h
  · rfl
  · rw [rho_of_ne h, rho_of_ne h.symm, PiNat.firstDiff_comm]

/-- For distinct points, `1 ≤ rho x y`. -/
theorem one_le_rho {x y : ShiftSpace N} : 1 ≤ rho x y := by
  rcases eq_or_ne x y with rfl | h
  · simp
  · rw [rho_of_ne h]
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)

/-- The canonical metric `d(x, y) = 2 ^ (-rho(x, y))` on `ShiftSpace N`. -/
noncomputable def shiftDist (x y : ShiftSpace N) : ℝ := by
  classical exact if x = y then 0 else (1 / 2 : ℝ) ^ (PiNat.firstDiff x y + 1)

/-- Definitional unfolding of `shiftDist`. -/
theorem shiftDist_def (x y : ShiftSpace N) :
    shiftDist x y =
      by classical exact if x = y then 0 else (1 / 2 : ℝ) ^ (PiNat.firstDiff x y + 1) :=
  rfl

@[simp, grind =]
theorem shiftDist_self (x : ShiftSpace N) : shiftDist x x = 0 := by
  classical simp [shiftDist_def]

/-- Evaluation of `shiftDist` on distinct points. -/
theorem shiftDist_of_ne {x y : ShiftSpace N} (h : x ≠ y) :
    shiftDist x y = (1 / 2 : ℝ) ^ (PiNat.firstDiff x y + 1) := by
  classical simp [shiftDist_def, h]

/-- `shiftDist` is half of Mathlib's `PiNat.dist`. -/
theorem shiftDist_eq_half_piNatDist (x y : ShiftSpace N) :
    shiftDist x y = (1 / 2 : ℝ) * @dist (ShiftSpace N) PiNat.dist x y := by
  rcases eq_or_ne x y with rfl | h
  · simp [PiNat.dist_self]
  · rw [shiftDist_of_ne h, PiNat.dist_eq_of_ne h, pow_succ']

/-- Symmetry of `shiftDist`. -/
theorem shiftDist_comm (x y : ShiftSpace N) : shiftDist x y = shiftDist y x := by
  simp [shiftDist_eq_half_piNatDist, PiNat.dist_comm]

/-- Nonnegativity of `shiftDist`. -/
theorem shiftDist_nonneg (x y : ShiftSpace N) : 0 ≤ shiftDist x y := by
  rw [shiftDist_eq_half_piNatDist]
  exact mul_nonneg (by positivity) (PiNat.dist_nonneg x y)

/-- Ultrametric inequality for `shiftDist`. -/
theorem shiftDist_triangle_nonarch (x y z : ShiftSpace N) :
    shiftDist x z ≤ max (shiftDist x y) (shiftDist y z) := by
  simp only [shiftDist_eq_half_piNatDist, ← mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  exact mul_le_mul_of_nonneg_left (PiNat.dist_triangle_nonarch x y z) (by positivity)

/-- Triangle inequality for `shiftDist`. -/
theorem shiftDist_triangle (x y z : ShiftSpace N) :
    shiftDist x z ≤ shiftDist x y + shiftDist y z := by
  simp only [shiftDist_eq_half_piNatDist, ← mul_add]
  exact mul_le_mul_of_nonneg_left (PiNat.dist_triangle x y z) (by positivity)

/-- `shiftDist x y = 0` implies `x = y`. -/
theorem eq_of_shiftDist_eq_zero {x y : ShiftSpace N} (h : shiftDist x y = 0) : x = y := by
  rw [shiftDist_eq_half_piNatDist, mul_eq_zero] at h
  rcases h with h0 | h0
  · norm_num at h0
  · exact PiNat.eq_of_dist_eq_zero x y h0

/-- Cylinder membership characterized by `shiftDist`. -/
theorem mem_cylinder_iff_shiftDist_le {x y : ShiftSpace N} {m : ℕ} :
    y ∈ PiNat.cylinder x m ↔ shiftDist y x ≤ (1 / 2 : ℝ) ^ (m + 1) := by
  rw [PiNat.mem_cylinder_iff_dist_le, shiftDist_eq_half_piNatDist, pow_succ']
  exact ⟨fun h ↦ mul_le_mul_of_nonneg_left h (by positivity),
    fun h ↦ le_of_mul_le_mul_left h (by positivity)⟩

/-- Open sets in the product topology of `ShiftSpace N` characterized by `shiftDist`. -/
theorem isOpen_iff_shiftDist (S : Set (ShiftSpace N)) :
    IsOpen S ↔ ∀ x ∈ S, ∃ ε > 0, ∀ y, shiftDist x y < ε → y ∈ S := by
  rw [PiNat.isOpen_iff_dist]
  constructor
  · intro h x hx
    obtain ⟨ε, hε, hball⟩ := h x hx
    refine ⟨ε / 2, half_pos hε, fun y hy ↦ hball y ?_⟩
    rw [shiftDist_eq_half_piNatDist] at hy
    linarith
  · intro h x hx
    obtain ⟨ε, hε, hball⟩ := h x hx
    refine ⟨ε, hε, fun y hy ↦ hball y ?_⟩
    rw [shiftDist_eq_half_piNatDist]
    linarith [PiNat.dist_nonneg x y]

/-- The metric space structure on `ShiftSpace N` induced by `shiftDist`, whose topology is
definitionally the product topology on `ℕ → Fin N`. -/
@[instance_reducible]
noncomputable def shiftMetricSpace (N : ℕ) : MetricSpace (ShiftSpace N) :=
  MetricSpace.ofDistTopology shiftDist shiftDist_self shiftDist_comm shiftDist_triangle
    isOpen_iff_shiftDist (fun _ _ ↦ eq_of_shiftDist_eq_zero)

/-- Definitional distance formula for `shiftMetricSpace`. -/
@[simp, grind =]
theorem shiftMetricSpace_dist_eq (x y : ShiftSpace N) :
    @dist (ShiftSpace N) (shiftMetricSpace N).toDist x y = shiftDist x y :=
  rfl

/-- The topology induced by `shiftMetricSpace N` is definitionally the product topology. -/
theorem topologicalSpace_shiftMetricSpace_eq (N : ℕ) :
    (shiftMetricSpace N).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (ShiftSpace N)) :=
  rfl

/-- `ShiftSpace N` is compact. -/
theorem compactSpace_shiftSpace (N : ℕ) : CompactSpace (ShiftSpace N) :=
  inferInstance

/-- `ShiftSpace N` is totally disconnected. -/
theorem totallyDisconnectedSpace_shiftSpace (N : ℕ) :
    TotallyDisconnectedSpace (ShiftSpace N) :=
  inferInstance

/-- `ShiftSpace N` is a perfect space when `2 ≤ N`. -/
theorem perfectSpace_shiftSpace {N : ℕ} (hN : 2 ≤ N) : PerfectSpace (ShiftSpace N) := by
  have hnt : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
  exact TauCeti.perfectSpace_pi

/-! ### Shift Operator and Inverse Branches -/

/-- The left shift operator `σ(x₁, x₂, ...) = (x₂, x₃, ...)`. -/
def shift (x : ShiftSpace N) : ShiftSpace N := fun n ↦ x (n + 1)

/-- Definitional expansion of `shift`. -/
theorem shift_def (x : ShiftSpace N) (n : ℕ) : shift x n = x (n + 1) := rfl

/-- `shift` is continuous. -/
theorem continuous_shift : Continuous (shift (N := N)) :=
  continuous_pi fun n ↦ continuous_apply (n + 1)

/-- The `l`-th inverse branch `σ_l(x₁, x₂, ...) = (l, x₁, x₂, ...)` of `shift`. -/
def invShift (l : Fin N) (x : ShiftSpace N) : ShiftSpace N := PiNat.prependWord [l] x

/-- Definitional expansion of `invShift`. -/
theorem invShift_def (l : Fin N) (x : ShiftSpace N) :
    invShift l x = PiNat.prependWord [l] x :=
  rfl

@[simp, grind =]
theorem invShift_zero (l : Fin N) (x : ShiftSpace N) : invShift l x 0 = l := by
  simp [invShift_def, PiNat.prependWord_apply_of_lt]

@[simp, grind =]
theorem invShift_succ (l : Fin N) (x : ShiftSpace N) (n : ℕ) :
    invShift l x (n + 1) = x n := by
  simpa [invShift_def, Nat.add_comm] using PiNat.prependWord_apply_length_add [l] x n

/-- `invShift l` is a right inverse of `shift`. -/
@[simp, grind =]
theorem shift_invShift (l : Fin N) (x : ShiftSpace N) : shift (invShift l x) = x := by
  ext n
  simp [shift_def]

/-- `shift` is surjective when `0 < N`. -/
theorem surjective_shift [NeZero N] : Function.Surjective (shift (N := N)) :=
  fun y ↦ ⟨invShift 0 y, shift_invShift 0 y⟩

/-- `invShift l` is injective. -/
theorem invShift_injective (l : Fin N) : Function.Injective (invShift l) := by
  intro x y h
  have := congrArg shift h
  simpa using this

/-- The range of `invShift l` is the length-1 word cylinder `[l]`. -/
theorem range_invShift (l : Fin N) :
    range (invShift l) = PiNat.wordCylinder [l] :=
  PiNat.range_prependWord [l]

/-- Any point `x` equals `invShift (x 0) (shift x)`. -/
theorem invShift_zero_shift (x : ShiftSpace N) : invShift (x 0) (shift x) = x := by
  ext n
  cases n with
  | zero => simp
  | succ n => simp [shift_def]

/-- The preimage of `y` under `shift` is the image of `Fin N` under `l ↦ invShift l y`,
so `shift` is `N`-to-1. -/
theorem preimage_shift_singleton (y : ShiftSpace N) :
    shift ⁻¹' {y} = range (fun l : Fin N ↦ invShift l y) := by
  ext x
  simp only [mem_preimage, mem_singleton_iff, mem_range]
  constructor
  · rintro rfl
    exact ⟨x 0, invShift_zero_shift x⟩
  · rintro ⟨l, rfl⟩
    exact shift_invShift l y

/-- Every point has exactly `N` preimages under `shift`. -/
theorem ncard_preimage_shift_singleton (y : ShiftSpace N) :
    (shift ⁻¹' {y}).ncard = N := by
  rw [preimage_shift_singleton]
  have hinj : Function.Injective (fun l : Fin N ↦ invShift l y) := by
    intro a b hab
    have := congrFun hab 0
    simpa using this
  rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- For `l ≠ k`, the ranges of `invShift l` and `invShift k` are disjoint. -/
theorem disjoint_range_invShift {l k : Fin N} (hlk : l ≠ k) :
    Disjoint (range (invShift l)) (range (invShift k)) := by
  rw [disjoint_left]
  rintro x ⟨a, rfl⟩ ⟨b, hab⟩
  have h0 := congrFun hab 0
  simp only [invShift_zero] at h0
  exact hlk h0.symm

/-- `ShiftSpace N` is the union of the ranges `range (invShift l)`. -/
theorem iUnion_range_invShift : ⋃ l : Fin N, range (invShift l) = univ := by
  ext x
  simp only [mem_iUnion, mem_range, mem_univ, iff_true]
  exact ⟨x 0, shift x, invShift_zero_shift x⟩

/-- `firstDiff` shifts by `1` under `invShift l` for distinct points. -/
theorem firstDiff_invShift {l : Fin N} {x y : ShiftSpace N} (hxy : x ≠ y) :
    PiNat.firstDiff (invShift l x) (invShift l y) = PiNat.firstDiff x y + 1 := by
  have hne : invShift l x ≠ invShift l y := (invShift_injective l).ne hxy
  apply le_antisymm
  · by_contra! hlt
    have heq := PiNat.apply_eq_of_lt_firstDiff hlt
    rw [invShift_succ, invShift_succ] at heq
    exact PiNat.apply_firstDiff_ne hxy heq
  · rw [← PiNat.mem_cylinder_iff_le_firstDiff hne]
    intro i hi
    cases i with
    | zero => simp
    | succ i =>
      simp only [invShift_succ]
      exact PiNat.apply_eq_of_lt_firstDiff (Nat.succ_lt_succ_iff.mp hi)

/-- `invShift l` is a contractive similarity with contraction ratio `1 / 2`. -/
theorem shiftDist_invShift (l : Fin N) (x y : ShiftSpace N) :
    shiftDist (invShift l x) (invShift l y) = (1 / 2 : ℝ) * shiftDist x y := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · have hne : invShift l x ≠ invShift l y := (invShift_injective l).ne hxy
    rw [shiftDist_of_ne hne, shiftDist_of_ne hxy, firstDiff_invShift hxy, pow_succ']

/-- `invShift l` is continuous. -/
theorem continuous_invShift (l : Fin N) : Continuous (invShift l) := by
  refine continuous_pi fun n ↦ ?_
  cases n with
  | zero => simp [continuous_const]
  | succ n => simpa using continuous_apply n

/-- The word-level inverse branch `σ_w(x) = w ⌢ x` for a finite word `w : List (Fin N)`. -/
def wordShift (w : List (Fin N)) (x : ShiftSpace N) : ShiftSpace N :=
  PiNat.prependWord w x

/-- Definitional expansion of `wordShift`. -/
theorem wordShift_def (w : List (Fin N)) (x : ShiftSpace N) :
    wordShift w x = PiNat.prependWord w x :=
  rfl

/-- `wordShift` on a single-letter word agrees with `invShift`. -/
@[simp, grind =]
theorem wordShift_singleton (l : Fin N) (x : ShiftSpace N) :
    wordShift [l] x = invShift l x :=
  rfl

/-- Composition of `wordShift` concatenates words. -/
@[simp, grind =]
theorem wordShift_append (v w : List (Fin N)) (x : ShiftSpace N) :
    wordShift (v ++ w) x = wordShift v (wordShift w x) :=
  PiNat.prependWord_append v w x

/-- `wordShift (l :: w)` equals `invShift l ∘ wordShift w`. -/
theorem wordShift_cons (l : Fin N) (w : List (Fin N)) (x : ShiftSpace N) :
    wordShift (l :: w) x = invShift l (wordShift w x) :=
  PiNat.prependWord_append [l] w x

/-- `wordShift w` is injective. -/
theorem wordShift_injective (w : List (Fin N)) : Function.Injective (wordShift w) := by
  intro x y h
  ext n
  have h1 := congrFun h (w.length + n)
  simp only [wordShift, PiNat.prependWord_apply_length_add] at h1
  exact congrArg Fin.val h1

/-- Contraction of `shiftDist` under `wordShift w`. -/
theorem shiftDist_wordShift (w : List (Fin N)) (x y : ShiftSpace N) :
    shiftDist (wordShift w x) (wordShift w y) = (1 / 2 : ℝ) ^ w.length * shiftDist x y := by
  induction w with
  | nil => simp [wordShift]
  | cons l w ih =>
    simp only [wordShift_cons, shiftDist_invShift, ih, List.length_cons, pow_succ', mul_assoc]

/-- The range of `wordShift w` is `PiNat.wordCylinder w`. -/
theorem range_wordShift (w : List (Fin N)) :
    range (wordShift w) = PiNat.wordCylinder w :=
  PiNat.range_prependWord w

/-- `ShiftSpace N` is the disjoint union of `wordShift w (ShiftSpace N)` over words of length
`m`. -/
theorem iUnion_range_wordShift_length (m : ℕ) :
    ⋃ w : { w : List (Fin N) // w.length = m }, range (wordShift w.1) = univ := by
  ext x
  simp only [mem_iUnion, mem_range, mem_univ, iff_true, Subtype.exists]
  refine ⟨(PiNat.res x m).reverse, by simp, fun n ↦ x (m + n), ?_⟩
  ext k
  apply congrArg Fin.val
  by_cases hk : k < m
  · have hk' : k < (PiNat.res x m).reverse.length := by simpa using hk
    have hmem : x ∈ PiNat.wordCylinder (PiNat.res x m).reverse :=
      PiNat.wordCylinder_reverse_res x m ▸ PiNat.self_mem_cylinder x m
    rw [wordShift, PiNat.prependWord_apply_of_lt hk',
      ← PiNat.mem_wordCylinder_iff.mp hmem k hk']
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hk)
    rw [wordShift]
    have hlen : (PiNat.res x m).reverse.length = m := by simp
    calc
      PiNat.prependWord (PiNat.res x m).reverse (fun j ↦ x (m + j)) (m + n)
        = PiNat.prependWord (PiNat.res x m).reverse (fun j ↦ x (m + j))
            ((PiNat.res x m).reverse.length + n) := by rw [hlen]
      _ = x (m + n) := PiNat.prependWord_apply_length_add _ _ _

end MetricAndShift

/-! ### Equidistributed Bernoulli Measure -/

section BernoulliMeasure

/-- The uniform probability measure on the finite alphabet `Fin N` (for `NeZero N`). -/
noncomputable def uniformFinMeasure (N : ℕ) : Measure (Fin N) :=
  Measure.uniformOfFinset Finset.univ

/-- Definitional expansion of `uniformFinMeasure`. -/
theorem uniformFinMeasure_def (N : ℕ) :
    uniformFinMeasure N = Measure.uniformOfFinset Finset.univ :=
  rfl

instance isProbabilityMeasure_uniformFinMeasure (N : ℕ) [NeZero N] :
    IsProbabilityMeasure (uniformFinMeasure N) := by
  refine ⟨?_⟩
  rw [uniformFinMeasure_def, Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin]
  have hN : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  exact ENNReal.div_self hN (ENNReal.natCast_ne_top N)

/-- The equidistributed Bernoulli measure `μ` on `ShiftSpace N`, assigning `N ^ (-m)` to every
cylinder set of length `m`. -/
noncomputable def bernoulliMeasure (N : ℕ) : Measure (ShiftSpace N) :=
  Measure.infinitePi (fun _ : ℕ ↦ uniformFinMeasure N)

/-- Definitional expansion of `bernoulliMeasure`. -/
theorem bernoulliMeasure_def (N : ℕ) :
    bernoulliMeasure N = Measure.infinitePi (fun _ : ℕ ↦ uniformFinMeasure N) :=
  rfl

instance isProbabilityMeasure_bernoulliMeasure (N : ℕ) [NeZero N] :
    IsProbabilityMeasure (bernoulliMeasure N) := by
  dsimp [bernoulliMeasure]
  infer_instance

/-- `bernoulliMeasure N` assigns `N⁻¹ ^ m` to every cylinder `PiNat.cylinder x m`. -/
theorem bernoulliMeasure_cylinder (N : ℕ) [NeZero N] (x : ShiftSpace N) (m : ℕ) :
    bernoulliMeasure N (PiNat.cylinder x m) = (N : ℝ≥0∞)⁻¹ ^ m := by
  rw [PiNat.cylinder_eq_pi, bernoulliMeasure,
    Measure.infinitePi_pi (μ := fun _ : ℕ ↦ uniformFinMeasure N)
      (fun i _ ↦ measurableSet_singleton (x i))]
  have hpt : ∀ i : ℕ, uniformFinMeasure N {x i} = (N : ℝ≥0∞)⁻¹ := by
    intro i
    simp [uniformFinMeasure]
  simp [hpt]

/-- `bernoulliMeasure N` assigns `N⁻¹ ^ w.length` to every word cylinder
`PiNat.wordCylinder w`. -/
theorem bernoulliMeasure_wordCylinder (N : ℕ) [NeZero N] (w : List (Fin N)) :
    bernoulliMeasure N (PiNat.wordCylinder w) = (N : ℝ≥0∞)⁻¹ ^ w.length := by
  obtain ⟨x, hx⟩ := PiNat.wordCylinder_nonempty w
  have hcyl : PiNat.wordCylinder w = PiNat.cylinder x w.length := by
    ext y
    rw [PiNat.mem_wordCylinder_iff, PiNat.mem_cylinder_iff]
    constructor
    · intro hy i hi
      rw [hy i hi, (PiNat.mem_wordCylinder_iff.mp hx i hi)]
    · intro hy i hi
      rw [hy i hi, (PiNat.mem_wordCylinder_iff.mp hx i hi)]
  rw [hcyl, bernoulliMeasure_cylinder]

/-- Every singleton `{x}` has `bernoulliMeasure N` equal to `0` when `2 ≤ N`. -/
theorem bernoulliMeasure_singleton {N : ℕ} (hN : 2 ≤ N) (x : ShiftSpace N) :
    bernoulliMeasure N {x} = 0 := by
  have : NeZero N := ⟨by omega⟩
  have hle : ∀ n : ℕ, bernoulliMeasure N {x} ≤ (N : ℝ≥0∞)⁻¹ ^ n := by
    intro n
    have hsub : ({x} : Set (ShiftSpace N)) ⊆ PiNat.cylinder x n := by
      intro y hy
      rw [Set.mem_singleton_iff.mp hy]
      exact PiNat.self_mem_cylinder x n
    calc
      bernoulliMeasure N {x} ≤ bernoulliMeasure N (PiNat.cylinder x n) := measure_mono hsub
      _ = (N : ℝ≥0∞)⁻¹ ^ n := bernoulliMeasure_cylinder N x n
  have htend : Tendsto (fun n : ℕ ↦ ((N : ℝ≥0∞)⁻¹) ^ n) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (ENNReal.inv_lt_one.mpr (by exact_mod_cast hN))
  exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend hle) bot_le

/-- `bernoulliMeasure N` has no atoms when `2 ≤ N`. -/
theorem noAtoms_bernoulliMeasure {N : ℕ} (hN : 2 ≤ N) :
    NullSingletonClass (bernoulliMeasure N) :=
  ⟨bernoulliMeasure_singleton hN⟩

end BernoulliMeasure

/-! ### Nested Finite Subsets `V_m`, `V_*`, `m`-Relations, and Deleted Neighbourhoods -/

section VertexSets

/-- The constant sequence `(l, l, ...)`, denoted `(l̇)` in the paper. -/
def fixedPt {N : ℕ} (l : Fin N) : ShiftSpace N := fun _ ↦ l

/-- Definitional expansion of `fixedPt`. -/
theorem fixedPt_def {N : ℕ} (l : Fin N) : fixedPt l = fun _ ↦ l := rfl

/-- Coordinate evaluation of `fixedPt`. -/
@[simp, grind =]
theorem fixedPt_apply {N : ℕ} (l : Fin N) (k : ℕ) : fixedPt l k = l := rfl

/-- `fixedPt l` is a fixed point of `shift`. -/
@[simp, grind =]
theorem shift_fixedPt {N : ℕ} (l : Fin N) : shift (fixedPt l) = fixedPt l := rfl

/-- `fixedPt l` is a fixed point of `invShift l`. -/
@[simp, grind =]
theorem invShift_fixedPt {N : ℕ} (l : Fin N) : invShift l (fixedPt l) = fixedPt l := by
  ext n
  cases n <;> simp

/-- `fixedPt` is injective. -/
theorem fixedPt_injective (N : ℕ) : Function.Injective (fixedPt (N := N)) := by
  intro a b h
  exact congrFun h 0

/-- The nested finite vertex sets `V_m ⊆ ShiftSpace N`, defined inductively by
`V_0 = { (l̇) | l ∈ Fin N }` and `V_{m+1} = ⋃ l, σ_l(V_m)`. -/
noncomputable def VSet (N : ℕ) : ℕ → Finset (ShiftSpace N)
  | 0 => by classical exact Finset.univ.image fixedPt
  | m + 1 => by classical exact Finset.univ.biUnion fun l ↦ (VSet N m).image (invShift l)

/-- Definitional unfolding of `VSet N 0`. -/
theorem VSet_zero (N : ℕ) :
    VSet N 0 = by classical exact Finset.univ.image fixedPt :=
  rfl

/-- Definitional unfolding of `VSet N (m + 1)`. -/
theorem VSet_succ (N m : ℕ) :
    VSet N (m + 1) =
      by classical exact Finset.univ.biUnion fun l ↦ (VSet N m).image (invShift l) :=
  rfl

/-- Membership in `VSet N 0`. -/
theorem mem_VSet_zero {N : ℕ} {p : ShiftSpace N} :
    p ∈ VSet N 0 ↔ ∃ l : Fin N, fixedPt l = p := by
  classical simp [VSet_zero]

/-- Membership in `VSet N (m + 1)`. -/
theorem mem_VSet_succ {N m : ℕ} {p : ShiftSpace N} :
    p ∈ VSet N (m + 1) ↔ ∃ l : Fin N, ∃ q ∈ VSet N m, invShift l q = p := by
  classical simp [VSet_succ]

/-- Characterization of `VSet N m`: a sequence lies in `VSet N m` iff it is eventually constant
from coordinate `m` onwards. -/
theorem mem_VSet_iff {N m : ℕ} {p : ShiftSpace N} :
    p ∈ VSet N m ↔ ∀ k, m ≤ k → p k = p m := by
  induction m generalizing p with
  | zero =>
    rw [mem_VSet_zero]
    constructor
    · rintro ⟨l, rfl⟩ k _
      rfl
    · intro h
      exact ⟨p 0, funext fun k ↦ (h k (Nat.zero_le k)).symm⟩
  | succ m ih =>
    rw [mem_VSet_succ]
    constructor
    · rintro ⟨l, q, hq, rfl⟩ k hk
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
      have hq' := (ih.mp hq) (m + j) (Nat.le_add_right m j)
      rw [show m + 1 + j = (m + j) + 1 by omega, invShift_succ]
      simpa [Nat.add_comm] using hq'
    · intro h
      refine ⟨p 0, shift p, ih.mpr fun k hk ↦ ?_, invShift_zero_shift p⟩
      simpa [shift_def] using h (k + 1) (Nat.succ_le_succ hk)

/-- `VSet N m` is a subset of `VSet N (m + 1)`. -/
theorem VSet_subset_succ (N m : ℕ) : VSet N m ⊆ VSet N (m + 1) := by
  intro p hp
  rw [mem_VSet_iff] at hp ⊢
  intro k hk
  rw [hp k (Nat.le_of_succ_le hk), hp (m + 1) (Nat.le_succ m)]

/-- Monotonicity of `VSet N` in the level `m`. -/
theorem VSet_mono {N m n : ℕ} (hmn : m ≤ n) : VSet N m ⊆ VSet N n := by
  induction hmn with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans (VSet_subset_succ N _)

/-- A point `p ∈ VSet N m` is fixed by `m`-truncation followed by constant tail `p m`. -/
theorem eq_of_mem_VSet_of_eq_prefix {N m : ℕ} {p q : ShiftSpace N}
    (hp : p ∈ VSet N m) (hq : q ∈ VSet N m) (hpref : ∀ i ≤ m, p i = q i) : p = q := by
  ext k
  by_cases hk : k ≤ m
  · exact congrArg Fin.val (hpref k hk)
  · have hm : m ≤ k := le_of_not_ge hk
    have heq : p k = q k := by
      rw [mem_VSet_iff.mp hp k hm, mem_VSet_iff.mp hq k hm, hpref m le_rfl]
    exact congrArg Fin.val heq

/-- Cardinality of `VSet N m` is `N ^ (m + 1)`. -/
theorem card_VSet (N m : ℕ) : (VSet N m).card = N ^ (m + 1) := by
  classical
  induction m with
  | zero =>
    rw [VSet_zero]
    convert Finset.card_image_of_injective Finset.univ (fixedPt_injective N)
    simp
  | succ m ih =>
    rw [VSet_succ]
    convert Finset.card_biUnion (s := (Finset.univ : Finset (Fin N)))
        (t := fun l ↦ (VSet N m).image (invShift l)) ?_ using 1
    · simp only [Finset.card_image_of_injective _ (invShift_injective _), ih, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, pow_succ']
    · intro l _ k _ hlk
      change Disjoint ((VSet N m).image (invShift l)) ((VSet N m).image (invShift k))
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨b, _, hab⟩
      have h0 := congrFun hab 0
      simp only [invShift_zero] at h0
      exact hlk h0.symm

/-- Characterization of `p ∈ VSet N (m + 1)` and `p ∉ VSet N m`: points in `VSet N (m + 1)`
whose `m`-th and `(m + 1)`-th coordinates differ. -/
theorem mem_VSet_succ_and_notMem_VSet_iff {N m : ℕ} {p : ShiftSpace N} :
    (p ∈ VSet N (m + 1) ∧ p ∉ VSet N m) ↔ p ∈ VSet N (m + 1) ∧ p m ≠ p (m + 1) := by
  rw [mem_VSet_iff, mem_VSet_iff]
  constructor
  · rintro ⟨hp, hnot⟩
    refine ⟨hp, fun hEq ↦ hnot fun k hk ↦ ?_⟩
    rcases eq_or_lt_of_le hk with rfl | hlt
    · rfl
    · rw [hp k hlt, hEq]
  · rintro ⟨hp, hne⟩
    refine ⟨hp, fun h ↦ hne ?_⟩
    exact (h (m + 1) (Nat.le_succ m)).symm

/-- The new vertices at level `m`, i.e., `V_0` when `m = 0` and `V_m \ V_{m-1}` when `m ≥ 1`. -/
noncomputable def VNew (N : ℕ) : ℕ → Finset (ShiftSpace N)
  | 0 => VSet N 0
  | m + 1 => by classical exact VSet N (m + 1) \ VSet N m

@[simp, grind =]
theorem VNew_zero (N : ℕ) : VNew N 0 = VSet N 0 := rfl

@[simp, grind =]
theorem VNew_succ (N m : ℕ) :
    VNew N (m + 1) = by classical exact VSet N (m + 1) \ VSet N m :=
  rfl

/-- Membership in `VNew N (m + 1)`. -/
theorem mem_VNew_succ_iff {N m : ℕ} {p : ShiftSpace N} :
    p ∈ VNew N (m + 1) ↔ p ∈ VSet N (m + 1) ∧ p ∉ VSet N m := by
  classical simp [VNew_succ]

/-- `VNew N m` is a subset of `VSet N m`. -/
theorem VNew_subset_VSet (N m : ℕ) : VNew N m ⊆ VSet N m := by
  cases m with
  | zero => exact Subset.rfl
  | succ m =>
    intro p hp
    exact (mem_VNew_succ_iff.mp hp).1

/-- Cardinality of `VNew N (m + 1)`. -/
theorem card_VNew_succ (N m : ℕ) :
    (VNew N (m + 1)).card = N ^ (m + 2) - N ^ (m + 1) := by
  classical
  rw [VNew_succ]
  convert Finset.card_sdiff_of_subset (VSet_subset_succ N m)
  · exact (card_VSet N (m + 1)).symm
  · exact (card_VSet N m).symm

/-- The union `V_* = ⋃ m, V_m`. -/
noncomputable def VStar (N : ℕ) : Set (ShiftSpace N) :=
  ⋃ m : ℕ, (VSet N m : Set (ShiftSpace N))

/-- Definitional expansion of `VStar`. -/
theorem VStar_def (N : ℕ) :
    VStar N = ⋃ m : ℕ, (VSet N m : Set (ShiftSpace N)) :=
  rfl

/-- Membership in `VStar N`. -/
theorem mem_VStar_iff {N : ℕ} {p : ShiftSpace N} :
    p ∈ VStar N ↔ ∃ m : ℕ, p ∈ VSet N m := by
  simp [VStar_def]

/-- `VStar N` is countable. -/
theorem countable_VStar (N : ℕ) : (VStar N).Countable :=
  Set.countable_iUnion fun m ↦ (VSet N m).countable_toSet

/-- `VStar N` has `bernoulliMeasure N` equal to `0` when `2 ≤ N`. -/
theorem bernoulliMeasure_VStar {N : ℕ} (hN : 2 ≤ N) :
    bernoulliMeasure N (VStar N) = 0 :=
  have := noAtoms_bernoulliMeasure hN
  (countable_VStar N).measure_zero (bernoulliMeasure N)

/-- Canonical sequence `p^m ∈ V_m` approaching `x` (with `p^m ∈ V_m` agreeing on first `m+1`
coordinates). -/
def approxSeq {N : ℕ} (x : ShiftSpace N) (m : ℕ) : ShiftSpace N :=
  fun k ↦ if k < m then x k else x m

/-- Definitional expansion of `approxSeq`. -/
theorem approxSeq_def {N : ℕ} (x : ShiftSpace N) (m : ℕ) :
    approxSeq x m = fun k ↦ if k < m then x k else x m :=
  rfl

/-- Coordinate evaluation of `approxSeq x m` for indices `< m`. -/
@[simp, grind =]
theorem approxSeq_apply_of_lt {N : ℕ} (x : ShiftSpace N) {m k : ℕ} (hk : k < m) :
    approxSeq x m k = x k := by
  simp [approxSeq_def, hk]

/-- Coordinate evaluation of `approxSeq x m` for indices `m ≤ k`. -/
@[simp, grind =]
theorem approxSeq_apply_of_ge {N : ℕ} (x : ShiftSpace N) {m k : ℕ} (hk : m ≤ k) :
    approxSeq x m k = x m := by
  simp [approxSeq_def, not_lt.mpr hk]

/-- `approxSeq x m` lies in `VSet N m`. -/
theorem approxSeq_mem_VSet {N : ℕ} (x : ShiftSpace N) (m : ℕ) :
    approxSeq x m ∈ VSet N m := by
  rw [mem_VSet_iff]
  intro k hk
  simp [hk]

/-- `approxSeq x m` agrees with `x` on indices `≤ m`. -/
theorem approxSeq_apply_of_le {N : ℕ} (x : ShiftSpace N) {m k : ℕ} (hk : k ≤ m) :
    approxSeq x m k = x k := by
  rcases lt_or_eq_of_le hk with hlt | rfl
  · exact approxSeq_apply_of_lt x hlt
  · exact approxSeq_apply_of_ge x le_rfl

/-- `approxSeq x m` converges to `x` as `m → ∞`. -/
theorem tendsto_approxSeq {N : ℕ} (x : ShiftSpace N) :
    Tendsto (approxSeq x) atTop (𝓝 x) := by
  rw [tendsto_pi_nhds]
  intro k
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.Ici_mem_atTop k] with m hm
  exact (approxSeq_apply_of_le x hm).symm

/-- `VStar N` is dense in `ShiftSpace N`. -/
theorem dense_VStar (N : ℕ) : Dense (VStar N) := by
  intro x
  refine mem_closure_of_tendsto (tendsto_approxSeq x) (Eventually.of_forall fun m ↦ ?_)
  exact mem_VStar_iff.mpr ⟨m, approxSeq_mem_VSet x m⟩

/-- A sequence of points in `VNew N m` (`m ≥ 1`) converging to `x` when `2 ≤ N`. -/
def approxNewSeq {N : ℕ} (hN : 2 ≤ N) (x : ShiftSpace N) (m : ℕ) : ShiftSpace N :=
  let l : Fin N := if x (m - 1) = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
  fun k ↦ if k < m then x k else l

/-- Definitional expansion of `approxNewSeq`. -/
theorem approxNewSeq_def {N : ℕ} (hN : 2 ≤ N) (x : ShiftSpace N) (m : ℕ) :
    approxNewSeq hN x m =
      let l : Fin N := if x (m - 1) = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
      fun k ↦ if k < m then x k else l :=
  rfl

/-- For `m ≥ 1`, `approxNewSeq hN x m` belongs to `VNew N m`. -/
theorem approxNewSeq_mem_VNew {N : ℕ} (hN : 2 ≤ N) (x : ShiftSpace N) {m : ℕ} (hm : 1 ≤ m) :
    approxNewSeq hN x m ∈ VNew N m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm 1 k, mem_VNew_succ_iff, mem_VSet_succ_and_notMem_VSet_iff]
  constructor
  · rw [mem_VSet_iff]
    intro j hj
    dsimp [approxNewSeq]
    rw [ite_eq_right (show ¬ (j < k + 1) by omega),
      ite_eq_right (show ¬ (k + 1 < k + 1) by omega)]
  · dsimp [approxNewSeq]
    rw [ite_eq_left (show k < k + 1 by omega),
      ite_eq_right (show ¬ (k + 1 < k + 1) by omega)]
    change x (k + 1 - 1) ≠ if x (k + 1 - 1) = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
    rw [Nat.add_one_sub_one]
    split_ifs with h
    · intro hEq
      have h1 : (x k).val = 1 := by simpa [h] using congrArg Fin.val hEq
      have h0 : (x k).val = 0 := congrArg Fin.val h
      omega
    · exact fun hEq ↦ h hEq

/-- `approxNewSeq hN x m` agrees with `x` on indices `< m`. -/
theorem approxNewSeq_apply_of_lt {N : ℕ} (hN : 2 ≤ N) (x : ShiftSpace N) {m i : ℕ} (hi : i < m) :
    approxNewSeq hN x m i = x i := by
  simp [approxNewSeq_def, hi]

/-- Tail value of `approxNewSeq hN x m` on indices `m ≤ i`. -/
theorem approxNewSeq_apply_of_ge {N : ℕ} (hN : 2 ≤ N) (x : ShiftSpace N) {m i : ℕ} (hi : m ≤ i) :
    approxNewSeq hN x m i =
      (if x (m - 1) = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩) := by
  simp [approxNewSeq_def, not_lt.mpr hi]

/-- `approxNewSeq hN x m` converges to `x` as `m → ∞`. -/
theorem tendsto_approxNewSeq {N : ℕ} (hN : 2 ≤ N) (x : ShiftSpace N) :
    Tendsto (approxNewSeq hN x) atTop (𝓝 x) := by
  rw [tendsto_pi_nhds]
  intro k
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.Ici_mem_atTop (k + 1)] with m hm
  exact (approxNewSeq_apply_of_lt hN x hm).symm

/-- Two points `p` and `q` are `m`-related (`p ~_m q`) if they agree on their first `m`
coordinates (`0, ..., m - 1`). -/
def mRel {N : ℕ} (m : ℕ) (p q : ShiftSpace N) : Prop :=
  ∀ i, i < m → p i = q i

/-- Definitional expansion of `mRel`. -/
theorem mRel_def {N : ℕ} (m : ℕ) (p q : ShiftSpace N) :
    mRel m p q = ∀ i, i < m → p i = q i :=
  rfl

instance instDecidableRelMRel (N m : ℕ) : DecidableRel (mRel (N := N) m) :=
  fun _ _ ↦ Nat.decidableBallLT _ _

/-- `mRel m` is an equivalence relation. -/
theorem mRel_equivalence (N m : ℕ) : Equivalence (mRel (N := N) m) where
  refl _ _ _ := rfl
  symm h i hi := (h i hi).symm
  trans h1 h2 i hi := (h1 i hi).trans (h2 i hi)

/-- `mRel 0` holds universally. -/
@[simp, grind =]
theorem mRel_zero {N : ℕ} (p q : ShiftSpace N) : mRel 0 p q ↔ True := by
  simp [mRel]

/-- `mRel m p q` is equivalent to `q ∈ PiNat.cylinder p m`. -/
theorem mRel_iff_mem_cylinder {N m : ℕ} {p q : ShiftSpace N} :
    mRel m p q ↔ q ∈ PiNat.cylinder p m := by
  simp [mRel, eq_comm]

/-- For `p, q ∈ VSet N m`, `mRel m p q` and `p ≠ q` implies `p m ≠ q m`. -/
theorem apply_m_ne_of_mRel_of_ne {N m : ℕ} {p q : ShiftSpace N}
    (hp : p ∈ VSet N m) (hq : q ∈ VSet N m) (hrel : mRel m p q) (hne : p ≠ q) :
    p m ≠ q m := by
  intro hEq
  exact hne (eq_of_mem_VSet_of_eq_prefix hp hq fun i hi ↦ by
    rcases lt_or_eq_of_le hi with hlt | rfl
    · exact hrel i hlt
    · exact hEq)

/-- Any two distinct points in `VSet N m` are separated by distance at least `(1 / 2) ^ (m + 1)`. -/
theorem pow_le_shiftDist_of_mem_VSet {N m : ℕ} {p q : ShiftSpace N}
    (hp : p ∈ VSet N m) (hq : q ∈ VSet N m) (hne : p ≠ q) :
    (1 / 2 : ℝ) ^ (m + 1) ≤ shiftDist p q := by
  rw [shiftDist_of_ne hne]
  have hle : PiNat.firstDiff p q ≤ m := by
    by_contra! hgt
    exact hne (eq_of_mem_VSet_of_eq_prefix hp hq fun i hi ↦
      PiNat.apply_eq_of_lt_firstDiff (hi.trans_lt hgt))
  exact pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.succ_le_succ hle)

/-- The `m`-equivalence class of `p` inside `VSet N m`. -/
noncomputable def mClass (N m : ℕ) (p : ShiftSpace N) : Finset (ShiftSpace N) :=
  (VSet N m).filter (fun q ↦ mRel m p q)

/-- Definitional expansion of `mClass`. -/
theorem mClass_def (N m : ℕ) (p : ShiftSpace N) :
    mClass N m p = (VSet N m).filter (fun q ↦ mRel m p q) :=
  rfl

/-- Membership in `mClass N m p`. -/
@[simp, grind =]
theorem mem_mClass_iff {N m : ℕ} {p q : ShiftSpace N} :
    q ∈ mClass N m p ↔ q ∈ VSet N m ∧ mRel m p q := by
  simp [mClass]

/-- The deleted neighbourhood `U_{p, m}` (`\mathcal{U}_{p, m}`) of immediate `m`-related
neighbours of `p` in `VSet N m` (distinct from `p`). -/
noncomputable def delNbhd (N m : ℕ) (p : ShiftSpace N) : Finset (ShiftSpace N) := by
  classical exact (VSet N m).filter (fun q ↦ q ≠ p ∧ mRel m p q)

/-- Definitional expansion of `delNbhd`. -/
theorem delNbhd_def (N m : ℕ) (p : ShiftSpace N) :
    delNbhd N m p = by classical exact (VSet N m).filter (fun q ↦ q ≠ p ∧ mRel m p q) :=
  rfl

/-- Membership in `delNbhd N m p`. -/
@[simp, grind =]
theorem mem_delNbhd_iff {N m : ℕ} {p q : ShiftSpace N} :
    q ∈ delNbhd N m p ↔ q ∈ VSet N m ∧ q ≠ p ∧ mRel m p q := by
  classical simp [delNbhd]

/-- Symmetry of `delNbhd`: for `p ∈ VSet N m`, `q ∈ delNbhd N m p ↔ p ∈ delNbhd N m q`. -/
theorem mem_delNbhd_comm {N m : ℕ} {p q : ShiftSpace N}
    (hp : p ∈ VSet N m) (hq : q ∈ VSet N m) :
    q ∈ delNbhd N m p ↔ p ∈ delNbhd N m q := by
  simp only [mem_delNbhd_iff, hp, hq, true_and]
  exact ⟨fun ⟨hne, hrel⟩ ↦ ⟨hne.symm, fun i hi ↦ (hrel i hi).symm⟩,
    fun ⟨hne, hrel⟩ ↦ ⟨hne.symm, fun i hi ↦ (hrel i hi).symm⟩⟩

/-- For `p ∈ VSet N m` and `q ∈ delNbhd N m p`, `shiftDist p q = (1 / 2) ^ (m + 1)`. -/
theorem shiftDist_eq_of_mem_delNbhd {N m : ℕ} {p q : ShiftSpace N}
    (hp : p ∈ VSet N m) (hq : q ∈ delNbhd N m p) :
    shiftDist p q = (1 / 2 : ℝ) ^ (m + 1) := by
  rcases mem_delNbhd_iff.mp hq with ⟨hqV, hne, hrel⟩
  refine le_antisymm ?_ (pow_le_shiftDist_of_mem_VSet hp hqV hne.symm)
  rw [← mem_cylinder_iff_shiftDist_le, ← mRel_iff_mem_cylinder]
  exact fun i hi ↦ (hrel i hi).symm

/-- Every `p ∈ VSet N m` has a unique neighbour in `mClass N m p` for each symbol `l : Fin N`,
given by agreeing with `p` on `< m` and equal to `l` from `m` onwards. -/
def mClassPoint {N : ℕ} (m : ℕ) (p : ShiftSpace N) (l : Fin N) : ShiftSpace N :=
  fun k ↦ if k < m then p k else l

/-- Definitional expansion of `mClassPoint`. -/
theorem mClassPoint_def {N : ℕ} (m : ℕ) (p : ShiftSpace N) (l : Fin N) :
    mClassPoint m p l = fun k ↦ if k < m then p k else l :=
  rfl

/-- Coordinate evaluation of `mClassPoint m p l` for indices `< m`. -/
@[simp, grind =]
theorem mClassPoint_apply_of_lt {N : ℕ} (m : ℕ) (p : ShiftSpace N) (l : Fin N) {k : ℕ}
    (hk : k < m) : mClassPoint m p l k = p k := by
  simp [mClassPoint_def, hk]

/-- Coordinate evaluation of `mClassPoint m p l` for indices `m ≤ k`. -/
@[simp, grind =]
theorem mClassPoint_apply_of_ge {N : ℕ} (m : ℕ) (p : ShiftSpace N) (l : Fin N) {k : ℕ}
    (hk : m ≤ k) : mClassPoint m p l k = l := by
  simp [mClassPoint_def, not_lt.mpr hk]

/-- `mClassPoint m p l` lies in `mClass N m p`. -/
theorem mClassPoint_mem_mClass {N : ℕ} (m : ℕ) (p : ShiftSpace N) (l : Fin N) :
    mClassPoint m p l ∈ mClass N m p := by
  rw [mem_mClass_iff, mem_VSet_iff]
  refine ⟨fun k hk ↦ ?_, fun i hi ↦ ?_⟩
  · simp [hk]
  · simp [hi]

/-- `mClassPoint m p` is injective in `l`. -/
theorem mClassPoint_injective {N : ℕ} (m : ℕ) (p : ShiftSpace N) :
    Function.Injective (mClassPoint m p) := by
  intro a b h
  have := congrFun h m
  simpa using this

/-- Every `q ∈ mClass N m p` is `mClassPoint m p (q m)`. -/
theorem eq_mClassPoint_of_mem_mClass {N m : ℕ} {p q : ShiftSpace N} (hq : q ∈ mClass N m p) :
    q = mClassPoint m p (q m) := by
  rcases mem_mClass_iff.mp hq with ⟨hqV, hrel⟩
  ext k
  by_cases hk : k < m
  · simp [hk, hrel k hk]
  · simp [not_lt.mp hk, mem_VSet_iff.mp hqV k (not_lt.mp hk)]

/-- Cardinality of `mClass N m p` is `N`. -/
theorem card_mClass (N m : ℕ) (p : ShiftSpace N) : (mClass N m p).card = N := by
  classical
  have heq : mClass N m p = Finset.univ.image (mClassPoint m p) := by
    ext q
    simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_mClass_iff]
    constructor
    · intro hq
      exact ⟨q m, (eq_mClassPoint_of_mem_mClass (mem_mClass_iff.mpr hq)).symm⟩
    · rintro ⟨l, rfl⟩
      exact mem_mClass_iff.mp (mClassPoint_mem_mClass m p l)
  rw [heq]
  convert Finset.card_image_of_injective Finset.univ (mClassPoint_injective m p)
  simp

/-- For `p ∈ VSet N m`, `delNbhd N m p` has cardinality `N - 1`. -/
theorem card_delNbhd {N m : ℕ} {p : ShiftSpace N} (hp : p ∈ VSet N m) :
    (delNbhd N m p).card = N - 1 := by
  classical
  have hdisj : delNbhd N m p = (mClass N m p).erase p := by
    ext q
    simp only [Finset.mem_erase, mem_delNbhd_iff, mem_mClass_iff]
    tauto
  have hp_mem : p ∈ mClass N m p := mem_mClass_iff.mpr ⟨hp, fun _ _ ↦ rfl⟩
  rw [hdisj]
  convert Finset.card_erase_of_mem hp_mem
  exact (card_mClass N m p).symm

/-- For `p ∈ VSet N m`, `delNbhd N (m + 1) p` has no points in `VSet N m` (all its elements lie
in `VNew N (m + 1)`). -/
theorem delNbhd_succ_subset_VNew {N m : ℕ} {p : ShiftSpace N} (hp : p ∈ VSet N m) :
    delNbhd N (m + 1) p ⊆ VNew N (m + 1) := by
  intro q hq
  rcases mem_delNbhd_iff.mp hq with ⟨hqV, hne, hrel⟩
  rw [mem_VNew_succ_iff]
  refine ⟨hqV, fun hqm ↦ hne ?_⟩
  exact eq_of_mem_VSet_of_eq_prefix hqm hp fun i hi ↦ (hrel i (Nat.lt_succ_of_le hi)).symm

/-- For `p, q ∈ VSet N m` (`m ≤ i`) with `q ∈ delNbhd N i p`, `i` is uniquely determined by
`shiftDist p q`. In particular, `delNbhd N i p` and `delNbhd N j p` are disjoint for `i ≠ j`. -/
theorem disjoint_delNbhd_of_ne {N i j : ℕ} (hij : i ≠ j) {p : ShiftSpace N}
    (hi : p ∈ VSet N i) (hj : p ∈ VSet N j) :
    Disjoint (delNbhd N i p) (delNbhd N j p) := by
  rw [Finset.disjoint_left]
  intro q hqi hqj
  have d1 := shiftDist_eq_of_mem_delNbhd hi hqi
  have d2 := shiftDist_eq_of_mem_delNbhd hj hqj
  rw [d1] at d2
  have hinj : Function.Injective (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) := by
    intro a b hab
    exact (pow_right_injective₀ (by norm_num) (by norm_num : (1 / 2 : ℝ) ≠ 1)) hab
  exact hij (Nat.succ.inj (hinj d2))

/-- For `m ≥ 1` and `p : ShiftSpace N`, the unique `m`-related ancestor of `p` in `VSet N (m - 1)`,
denoted `q^{N-1} = (p₁ ... p_{m-1} ṗ_m)` in the paper. -/
def mParent {N : ℕ} (m : ℕ) (p : ShiftSpace N) : ShiftSpace N :=
  fun k ↦ if k < m then p k else p (m - 1)

/-- Definitional expansion of `mParent`. -/
theorem mParent_def {N : ℕ} (m : ℕ) (p : ShiftSpace N) :
    mParent m p = fun k ↦ if k < m then p k else p (m - 1) :=
  rfl

/-- Coordinate evaluation of `mParent m p` for indices `< m`. -/
@[simp, grind =]
theorem mParent_apply_of_lt {N : ℕ} (m : ℕ) (p : ShiftSpace N) {k : ℕ} (hk : k < m) :
    mParent m p k = p k := by
  simp [mParent_def, hk]

/-- Coordinate evaluation of `mParent m p` for indices `m ≤ k`. -/
@[simp, grind =]
theorem mParent_apply_of_ge {N : ℕ} (m : ℕ) (p : ShiftSpace N) {k : ℕ} (hk : m ≤ k) :
    mParent m p k = p (m - 1) := by
  simp [mParent_def, not_lt.mpr hk]

/-- At coordinate `0`, `mParent (m + 1) p 0 = p 0`. -/
theorem mParent_apply_zero {N : ℕ} (m : ℕ) (p : ShiftSpace N) :
    mParent (m + 1) p 0 = p 0 :=
  mParent_apply_of_lt (m + 1) p (Nat.succ_pos m)

/-- `mParent m p` belongs to `VSet N (m - 1)` for `1 ≤ m`. -/
theorem mParent_mem_VSet {N m : ℕ} (hm : 1 ≤ m) (p : ShiftSpace N) :
    mParent m p ∈ VSet N (m - 1) := by
  rw [mem_VSet_iff]
  intro k hk
  rcases eq_or_lt_of_le hk with rfl | hgt
  · rfl
  · have h1 : ¬ k < m := by omega
    have h2 : m - 1 < m := Nat.sub_lt hm Nat.one_pos
    dsimp [mParent]
    rw [ite_eq_right h1, ite_eq_left h2]

/-- For `p ∈ VSet N m` and `p ∉ VSet N (m - 1)` (`1 ≤ m`), `mParent m p ∈ delNbhd N m p`. -/
theorem mParent_mem_delNbhd {N m : ℕ} (hm : 1 ≤ m) {p : ShiftSpace N}
    (hp : p ∈ VSet N m ∧ p ∉ VSet N (m - 1)) :
    mParent m p ∈ delNbhd N m p := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm 1 k] at hp ⊢
  have hm' : 1 ≤ k + 1 := by omega
  rw [Nat.add_one_sub_one] at hp
  rw [mem_VSet_succ_and_notMem_VSet_iff] at hp
  rw [mem_delNbhd_iff]
  have hpar := mParent_mem_VSet hm' p
  rw [Nat.add_one_sub_one] at hpar
  refine ⟨VSet_subset_succ N k hpar, ?_, ?_⟩
  · intro hEq
    have h1 := congrFun hEq (k + 1)
    dsimp [mParent] at h1
    rw [ite_eq_right (show ¬ (k + 1 < k + 1) by omega)] at h1
    change p (k + 1 - 1) = p (k + 1) at h1
    rw [Nat.add_one_sub_one] at h1
    exact hp.2 h1
  · intro i hi
    simp [mParent, hi]

/-- The subset `U_{p, m} = delNbhd N m p \ VSet N (m - 1)` of immediate `m`-neighbours of `p`
that also lie in `VSet N m \ VSet N (m - 1)`. -/
noncomputable def newDelNbhd (N m : ℕ) (p : ShiftSpace N) : Finset (ShiftSpace N) := by
  classical exact (delNbhd N m p).filter (fun q ↦ q ∉ VSet N (m - 1))

/-- Definitional expansion of `newDelNbhd`. -/
theorem newDelNbhd_def (N m : ℕ) (p : ShiftSpace N) :
    newDelNbhd N m p =
      by classical exact (delNbhd N m p).filter (fun q ↦ q ∉ VSet N (m - 1)) :=
  rfl

/-- Membership in `newDelNbhd N m p`. -/
@[simp, grind =]
theorem mem_newDelNbhd_iff {N m : ℕ} {p q : ShiftSpace N} :
    q ∈ newDelNbhd N m p ↔ q ∈ delNbhd N m p ∧ q ∉ VSet N (m - 1) := by
  classical simp [newDelNbhd]

/-- For `1 ≤ m` and `p ∈ VSet N m` with `p ∉ VSet N (m - 1)`, `delNbhd N m p` splits into
`{mParent m p}` and `newDelNbhd N m p`. -/
theorem delNbhd_eq_insert_newDelNbhd {N m : ℕ} (hm : 1 ≤ m) {p : ShiftSpace N}
    (hp : p ∈ VSet N m ∧ p ∉ VSet N (m - 1)) :
    delNbhd N m p = by classical exact insert (mParent m p) (newDelNbhd N m p) := by
  classical
  ext q
  simp only [Finset.mem_insert, mem_newDelNbhd_iff]
  constructor
  · intro hq
    by_cases hqm : q ∈ VSet N (m - 1)
    · left
      rcases mem_delNbhd_iff.mp hq with ⟨_, _, hrel⟩
      refine eq_of_mem_VSet_of_eq_prefix hqm (mParent_mem_VSet hm p) fun i hi ↦ ?_
      have him : i < m := by omega
      simp [mParent, him, (hrel i him).symm]
    · right
      exact ⟨hq, hqm⟩
  · rintro (rfl | ⟨hq, _⟩)
    · exact mParent_mem_delNbhd hm hp
    · exact hq

/-- `mParent m p ∉ newDelNbhd N m p` for `1 ≤ m`. -/
theorem mParent_notMem_newDelNbhd {N m : ℕ} (hm : 1 ≤ m) (p : ShiftSpace N) :
    mParent m p ∉ newDelNbhd N m p := by
  simp [mem_newDelNbhd_iff, mParent_mem_VSet hm p]

/-- Cardinality of `newDelNbhd N m p` is `N - 2` when `1 ≤ m` and `p ∈ VSet N m` with
`p ∉ VSet N (m - 1)`. -/
theorem card_newDelNbhd {N m : ℕ} (hm : 1 ≤ m) {p : ShiftSpace N}
    (hp : p ∈ VSet N m ∧ p ∉ VSet N (m - 1)) :
    (newDelNbhd N m p).card = N - 2 := by
  classical
  have h1 := card_delNbhd hp.1
  rw [delNbhd_eq_insert_newDelNbhd hm hp] at h1
  convert h1 using 0
  have hcard : (insert (mParent m p) (newDelNbhd N m p)).card = (newDelNbhd N m p).card + 1 :=
    Finset.card_insert_of_notMem (mParent_notMem_newDelNbhd hm p)
  omega

/-- Symmetry of `newDelNbhd`: for `p, q ∈ VSet N m \ VSet N (m - 1)`,
`q ∈ newDelNbhd N m p ↔ p ∈ newDelNbhd N m q`. -/
theorem mem_newDelNbhd_comm {N m : ℕ} {p q : ShiftSpace N}
    (hp : p ∈ VSet N m ∧ p ∉ VSet N (m - 1))
    (hq : q ∈ VSet N m ∧ q ∉ VSet N (m - 1)) :
    q ∈ newDelNbhd N m p ↔ p ∈ newDelNbhd N m q := by
  simp only [mem_newDelNbhd_iff, mem_delNbhd_comm hp.1 hq.1, hp.2, hq.2, not_false_eq_true,
    and_true]

/-- `newDelNbhd N m p` is a subset of `VNew N m` (for `1 ≤ m`). -/
theorem newDelNbhd_subset_VNew {N m : ℕ} (hm : 1 ≤ m) (p : ShiftSpace N) :
    newDelNbhd N m p ⊆ VNew N m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm 1 k]
  intro q hq
  rw [mem_newDelNbhd_iff, mem_delNbhd_iff] at hq
  exact mem_VNew_succ_iff.mpr ⟨hq.1.1, hq.2⟩

/-- The birth level of `p`: the least `n` such that `p ∈ VSet N n` (or `0` if `p ∉ VStar N`). -/
noncomputable def birthLevel (N : ℕ) (p : ShiftSpace N) : ℕ := by
  classical exact if h : ∃ n, p ∈ VSet N n then Nat.find h else 0

/-- Definitional expansion of `birthLevel`. -/
theorem birthLevel_def (N : ℕ) (p : ShiftSpace N) :
    birthLevel N p = by classical exact if h : ∃ n, p ∈ VSet N n then Nat.find h else 0 :=
  rfl

/-- For `p ∈ VSet N m`, `birthLevel N p ≤ m`. -/
theorem birthLevel_le {N m : ℕ} {p : ShiftSpace N} (hp : p ∈ VSet N m) :
    birthLevel N p ≤ m := by
  classical
  have h : ∃ n, p ∈ VSet N n := ⟨m, hp⟩
  rw [birthLevel, dite_eq_left h]
  exact Nat.find_min' h hp

/-- For `p ∈ VStar N`, `p ∈ VSet N (birthLevel N p)`. -/
theorem mem_VSet_birthLevel {N : ℕ} {p : ShiftSpace N} (hp : p ∈ VStar N) :
    p ∈ VSet N (birthLevel N p) := by
  classical
  have h : ∃ n, p ∈ VSet N n := mem_VStar_iff.mp hp
  rw [birthLevel, dite_eq_left h]
  exact Nat.find_spec h

/-- For `p ∈ VStar N`, `p ∈ VNew N (birthLevel N p)`. -/
theorem mem_VNew_birthLevel {N : ℕ} {p : ShiftSpace N} (hp : p ∈ VStar N) :
    p ∈ VNew N (birthLevel N p) := by
  have hspec := mem_VSet_birthLevel hp
  cases hb : birthLevel N p with
  | zero => simpa [VNew_zero, hb] using hspec
  | succ k =>
    rw [mem_VNew_succ_iff]
    refine ⟨hb ▸ hspec, fun hprev ↦ ?_⟩
    have hle : birthLevel N p ≤ k := birthLevel_le hprev
    omega

/-- `birthLevel N p = m` whenever `p ∈ VNew N m`. -/
theorem birthLevel_eq_iff {N m : ℕ} {p : ShiftSpace N} (hp : p ∈ VNew N m) :
    birthLevel N p = m := by
  have hpV : p ∈ VSet N m := VNew_subset_VSet N m hp
  apply le_antisymm (birthLevel_le hpV)
  cases m with
  | zero => exact Nat.zero_le _
  | succ k =>
    by_contra! hlt
    have hle : birthLevel N p ≤ k := Nat.lt_succ_iff.mp hlt
    have hmem : p ∈ VSet N k :=
      VSet_mono hle (mem_VSet_birthLevel (mem_VStar_iff.mpr ⟨k + 1, hpV⟩))
    exact (mem_VNew_succ_iff.mp hp).2 hmem

/-- For `p ∈ VSet N m` and `q ∈ delNbhd N i p` (`birthLevel N p ≤ i ≤ m`),
`q ∈ VSet N m`. -/
theorem mem_VSet_of_mem_delNbhd {N m i : ℕ} {p q : ShiftSpace N} (him : i ≤ m)
    (hq : q ∈ delNbhd N i p) : q ∈ VSet N m :=
  VSet_mono him (mem_delNbhd_iff.mp hq).1

/-! ### Connecting Chains Between `V_0` and `V_m \ V_{m-1}` -/

/-- The strictly increasing list of indices `n < m` where `p n ≠ p (n + 1)`. -/
def diffIndices {N : ℕ} (m : ℕ) (p : ShiftSpace N) : List ℕ :=
  (List.range m).filter (fun n ↦ decide (p n ≠ p (n + 1)))

/-- Definitional expansion of `diffIndices`. -/
theorem diffIndices_def {N : ℕ} (m : ℕ) (p : ShiftSpace N) :
    diffIndices m p = (List.range m).filter (fun n ↦ decide (p n ≠ p (n + 1))) :=
  rfl

/-- Every element of `diffIndices m p` is `< m` and satisfies `p n ≠ p (n + 1)`. -/
theorem mem_diffIndices_iff {N m n : ℕ} {p : ShiftSpace N} :
    n ∈ diffIndices m p ↔ n < m ∧ p n ≠ p (n + 1) := by
  simp [diffIndices, List.mem_filter, List.mem_range]

/-- `diffIndices m p` is strictly increasing. -/
theorem pairwise_lt_diffIndices {N m : ℕ} (p : ShiftSpace N) :
    (diffIndices m p).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range

/-- The chain of points `r^{n_i} = (p_0 ... p_{n_i} ṗ_{n_i + 1})` connecting `r^0 = fixedPt (p 0)`
to `p ∈ V_m \ V_{m-1}` (via `n + 1 ∈ [1, ..., m]` in 1-indexed notation, corresponding to `n`
where `p n ≠ p (n + 1)`). -/
def chainPoint {N : ℕ} (p : ShiftSpace N) (n : ℕ) : ShiftSpace N :=
  fun k ↦ if k ≤ n then p k else p (n + 1)

/-- Definitional expansion of `chainPoint`. -/
theorem chainPoint_def {N : ℕ} (p : ShiftSpace N) (n : ℕ) :
    chainPoint p n = fun k ↦ if k ≤ n then p k else p (n + 1) :=
  rfl

/-- Coordinate evaluation of `chainPoint p n` for indices `≤ n`. -/
@[simp, grind =]
theorem chainPoint_apply_of_le {N : ℕ} (p : ShiftSpace N) {n k : ℕ} (hk : k ≤ n) :
    chainPoint p n k = p k := by
  simp [chainPoint_def, hk]

/-- Coordinate evaluation of `chainPoint p n` for indices `n < k`. -/
@[simp, grind =]
theorem chainPoint_apply_of_gt {N : ℕ} (p : ShiftSpace N) {n k : ℕ} (hk : n < k) :
    chainPoint p n k = p (n + 1) := by
  simp [chainPoint_def, not_le.mpr hk]

/-- At coordinate `0`, `chainPoint p n 0 = p 0`. -/
theorem chainPoint_apply_zero {N : ℕ} (p : ShiftSpace N) (n : ℕ) :
    chainPoint p n 0 = p 0 :=
  chainPoint_apply_of_le p (Nat.zero_le n)

/-- `chainPoint p n` belongs to `VSet N (n + 1)`. -/
theorem chainPoint_mem_VSet {N : ℕ} (p : ShiftSpace N) (n : ℕ) :
    chainPoint p n ∈ VSet N (n + 1) := by
  rw [mem_VSet_iff]
  intro k hk
  simp [chainPoint, show ¬ (k ≤ n) by omega, show ¬ (n + 1 ≤ n) by omega]

/-- If `p n ≠ p (n + 1)`, then `chainPoint p n ∈ VNew N (n + 1)`. -/
theorem chainPoint_mem_VNew {N : ℕ} {p : ShiftSpace N} {n : ℕ} (hne : p n ≠ p (n + 1)) :
    chainPoint p n ∈ VNew N (n + 1) := by
  rw [mem_VNew_succ_iff, mem_VSet_succ_and_notMem_VSet_iff]
  refine ⟨chainPoint_mem_VSet p n, ?_⟩
  simpa [chainPoint] using hne

/-- Connecting property: if `p k = p (k + 1)` for all `k < n` and `p n ≠ p (n + 1)`, then
`fixedPt (p 0) ∈ delNbhd N (n + 1) (chainPoint p n)`. -/
theorem fixedPt_mem_delNbhd_chainPoint {N : ℕ} {p : ShiftSpace N} {n : ℕ}
    (hflat : ∀ k < n, p k = p (k + 1)) (hne : p n ≠ p (n + 1)) :
    fixedPt (p 0) ∈ delNbhd N (n + 1) (chainPoint p n) := by
  have hp0 : ∀ k ≤ n, p k = p 0 := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih => rw [← hflat k (by omega), ih (by omega)]
  rw [mem_delNbhd_iff]
  refine ⟨VSet_mono (Nat.zero_le _) (mem_VSet_zero.mpr ⟨p 0, rfl⟩), ?_, ?_⟩
  · intro hEq
    have := congrFun hEq (n + 1)
    simp only [fixedPt, chainPoint, show ¬ (n + 1 ≤ n) by omega, ↓reduceIte] at this
    exact hne (by rw [hp0 n le_rfl, this])
  · intro i hi
    simp only [chainPoint, show i ≤ n by omega, ↓reduceIte, fixedPt]
    exact hp0 i (by omega)

/-- Consecutive chain points are `(n₂ + 1)`-related neighbours. -/
theorem chainPoint_mem_delNbhd_chainPoint {N : ℕ} {p : ShiftSpace N} {n₁ n₂ : ℕ}
    (hlt : n₁ < n₂) (hflat : ∀ k, n₁ < k → k < n₂ → p k = p (k + 1))
    (hne : p n₂ ≠ p (n₂ + 1)) :
    chainPoint p n₁ ∈ delNbhd N (n₂ + 1) (chainPoint p n₂) := by
  have hconst : ∀ k, n₁ < k → k ≤ n₂ → p k = p (n₁ + 1) := by
    intro k hk1 hk2
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk1) with rfl | hk1'
      · rfl
      · rw [← hflat k hk1' (by omega), ih hk1' (by omega)]
  rw [mem_delNbhd_iff]
  refine ⟨VSet_mono (by omega) (chainPoint_mem_VSet p n₁), ?_, ?_⟩
  · intro hEq
    have := congrFun hEq (n₂ + 1)
    simp only [chainPoint, show ¬ (n₂ + 1 ≤ n₁) by omega, show ¬ (n₂ + 1 ≤ n₂) by omega,
      ↓reduceIte] at this
    exact hne (by rw [hconst n₂ hlt le_rfl, this])
  · intro i hi
    have hi' : i ≤ n₂ := by omega
    simp only [chainPoint, hi', ↓reduceIte]
    split_ifs with hin1
    · rfl
    · exact hconst i (not_le.mp hin1) hi'

/-- For `p ∈ VSet N (m + 1)`, `chainPoint p m = p`. -/
theorem chainPoint_self_of_mem_VSet {N m : ℕ} {p : ShiftSpace N} (hp : p ∈ VSet N (m + 1)) :
    chainPoint p m = p := by
  ext k
  by_cases hk : k ≤ m
  · simp [chainPoint, hk]
  · simp [chainPoint, hk, mem_VSet_iff.mp hp k (by omega)]

/-- Any `p ∈ VSet N m` is connected to any `r ∈ VSet N 0` by a finite chain of `k`-related
points (so a function constant on all `delNbhd N k r` is constant on `VSet N m`). -/
theorem eq_const_on_VSet_of_eq_delNbhd {N m : ℕ} {u : ShiftSpace N → ℝ}
    (hconst : ∀ i ≤ m, ∀ p ∈ VSet N i, ∀ q ∈ delNbhd N i p, u q = u p) :
    ∀ p ∈ VSet N m, ∀ r ∈ VSet N 0, u p = u r := by
  have hV0 : ∀ r₁ ∈ VSet N 0, ∀ r₂ ∈ VSet N 0, u r₁ = u r₂ := by
    intro r₁ hr₁ r₂ hr₂
    rcases eq_or_ne r₁ r₂ with rfl | hne
    · rfl
    · exact hconst 0 (Nat.zero_le _) r₂ hr₂ r₁
        (mem_delNbhd_iff.mpr ⟨hr₁, hne, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩)
  induction m with
  | zero =>
    intro p hp r₀ hr₀
    exact hV0 p hp r₀ hr₀
  | succ m ih =>
    have ih' := ih fun i hi p hp q hq ↦ hconst i (Nat.le_succ_of_le hi) p hp q hq
    intro p hp r₀ hr₀
    by_cases hpm : p ∈ VSet N m
    · exact ih' p hpm r₀ hr₀
    · have hp_sdiff : p ∈ VSet N (m + 1) ∧ p ∉ VSet N m := ⟨hp, hpm⟩
      have hpar_V : mParent (m + 1) p ∈ VSet N m := mParent_mem_VSet (Nat.succ_pos m) p
      have hpar_del : mParent (m + 1) p ∈ delNbhd N (m + 1) p :=
        mParent_mem_delNbhd (Nat.succ_pos m) hp_sdiff
      have hstep : u (mParent (m + 1) p) = u p :=
        hconst (m + 1) le_rfl p hp (mParent (m + 1) p) hpar_del
      rw [← hstep]
      exact ih' (mParent (m + 1) p) hpar_V r₀ hr₀

end VertexSets

end Papers.arxiv_1907_09139

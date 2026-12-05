/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.InformationTheory.Hamming

import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Matrix.Basic

/-!
# Discrete Principal Coordinate Descent (DPCD): Domains, Operators, and Algorithm 1

Core definitions, algebraic properties, and feasibility invariants for the binary optimization
framework and Discrete Principal Coordinate Descent (DPCD) algorithm of Xiong et al.
(*Fast Large-Scale Discrete Optimization Based on Principal Coordinate Descent*,
`arXiv:1909.07079v3`).

## Main declarations

- **Domains and extrema**: `Papers.arxiv_1909_07079.unitCube`,
  `Papers.arxiv_1909_07079.binaryCube`, `Papers.arxiv_1909_07079.binaryCubeFinset`,
  `Papers.arxiv_1909_07079.fMax`, `Papers.arxiv_1909_07079.fMin`,
  `Papers.arxiv_1909_07079.omegaSet`, `Papers.arxiv_1909_07079.allOnes`,
  `Papers.arxiv_1909_07079.allNegOnes`, `Papers.arxiv_1909_07079.convex_unitCube`,
  `Papers.arxiv_1909_07079.card_binaryCubeFinset`,
  `Papers.arxiv_1909_07079.mem_omegaSet_some_iff_card_ones`,
  `Papers.arxiv_1909_07079.omegaSet_some_nonempty_iff`.
- **Entrywise norms and sign**: `Papers.arxiv_1909_07079.entrywiseL1Norm`,
  `Papers.arxiv_1909_07079.vecL1Norm`, `Papers.arxiv_1909_07079.frobeniusNormSq`,
  `Papers.arxiv_1909_07079.frobeniusNorm`, `Papers.arxiv_1909_07079.binarySign`,
  `Papers.arxiv_1909_07079.binarySignVec`.
- **Principal coordinates and SGM**: `Papers.arxiv_1909_07079.IsPrincipalCoord`,
  `Papers.arxiv_1909_07079.linearSurrogate`, `Papers.arxiv_1909_07079.sgmStep`,
  `Papers.arxiv_1909_07079.sgmIter`, `Papers.arxiv_1909_07079.sgmStep_minimizes_linearSurrogate`.
- **DPCD (Algorithm 1)**: `Papers.arxiv_1909_07079.empiricalPosThreshold`,
  `Papers.arxiv_1909_07079.empiricalNegThreshold`, `Papers.arxiv_1909_07079.posPrincipalSet`,
  `Papers.arxiv_1909_07079.negPrincipalSet`, `Papers.arxiv_1909_07079.topK`,
  `Papers.arxiv_1909_07079.dpcdFlipSet`, `Papers.arxiv_1909_07079.dpcdStep`,
  `Papers.arxiv_1909_07079.dpcdIter`, `Papers.arxiv_1909_07079.dpcdStep_mem_omegaSet`,
  `Papers.arxiv_1909_07079.dpcdIter_mem_omegaSet`,
  `Papers.arxiv_1909_07079.dpcdStep_eq_neg_binarySign_of_mem_flipSet`.
- **Neighborhood search and `Fin 4` benchmark**: `Papers.arxiv_1909_07079.hammingDistVec`,
  `Papers.arxiv_1909_07079.neighborsUnconstrained`,
  `Papers.arxiv_1909_07079.neighborsConstrained`, `Papers.arxiv_1909_07079.neighbors`,
  `Papers.arxiv_1909_07079.neighbors_subset_omegaSet`,
  `Papers.arxiv_1909_07079.neighborsUnconstrained_fin4_example`,
  `Papers.arxiv_1909_07079.neighborsConstrained_fin4_example`.

## Source correspondence

Corresponds to `nips_DPCD.tex` (`arXiv:1909.07079v3`):
- Section 1 (Eqs. 1–3): `binaryCube`, `omegaSet`, `mem_omegaSet_some_iff_card_ones`.
- Section 3.1: `entrywiseL1Norm`, `vecL1Norm`, `frobeniusNorm`, `binarySign`, `binarySignVec`,
  `hammingDistVec`.
- Section 3.2 (Definition 1, Eqs. 4–8, Algorithm 1): `IsPrincipalCoord`, `linearSurrogate`,
  `sgmStep`, `empiricalPosThreshold`, `empiricalNegThreshold`, `posPrincipalSet`,
  `negPrincipalSet`, `topK`, `dpcdFlipSet`, `dpcdStep`, `dpcdIter`, `neighborsUnconstrained`,
  `neighborsConstrained`, `neighbors`.

## Formalization Notes

All definitions match the standing conventions of Sections 1 and 3 (`nips_DPCD.tex`,
`arXiv:1909.07079v3`).
-/

public section

noncomputable section

open Finset Function Set
open scoped Gradient RealInnerProductSpace

namespace Papers.arxiv_1909_07079

/-! ### Domains `[-1, 1]^n`, `{-1, 1}^n`, and `Ω_r` -/

section Domains

variable {n : ℕ}

/-- The closed hypercube `[-1, 1]^n` inside `EuclideanSpace ℝ (Fin n)`. -/
@[expose] def unitCube (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, x i ∈ Icc (-1 : ℝ) 1}

/-- Definitional unfolding of `unitCube`. -/
theorem unitCube_def (n : ℕ) :
    unitCube n = {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Icc (-1 : ℝ) 1} := rfl

@[simp, grind =]
theorem mem_unitCube_iff {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ unitCube n ↔ ∀ i, -1 ≤ x i ∧ x i ≤ 1 := Iff.rfl

/-- The hypercube `[-1, 1]^n` is convex. -/
theorem convex_unitCube (n : ℕ) : Convex ℝ (unitCube n) := by
  intro x hx y hy a b ha hb hab i
  have hxi := mem_unitCube_iff.mp hx i
  have hyi := mem_unitCube_iff.mp hy i
  have hcomb : (a • x + b • y) i = a * x i + b * y i := rfl
  rw [Set.mem_Icc, hcomb]
  constructor <;> nlinarith

/-- The binary hypercube `{-1, 1}^n` inside `EuclideanSpace ℝ (Fin n)`. -/
@[expose] def binaryCube (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, x i = 1 ∨ x i = -1}

/-- Definitional unfolding of `binaryCube`. -/
theorem binaryCube_def (n : ℕ) :
    binaryCube n = {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i = 1 ∨ x i = -1} := rfl

@[simp, grind =]
theorem mem_binaryCube_iff {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ binaryCube n ↔ ∀ i, x i = 1 ∨ x i = -1 := Iff.rfl

/-- Every point of `{-1, 1}^n` lies in `[-1, 1]^n`. -/
theorem binaryCube_subset_unitCube (n : ℕ) : binaryCube n ⊆ unitCube n := by
  intro x hx i
  rcases mem_binaryCube_iff.mp hx i with h | h <;> simp [h]

/-- Every coordinate of a binary vector squares to `1`. -/
theorem sq_eq_one_of_mem_binaryCube {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ binaryCube n) (i : Fin n) : x i ^ 2 = 1 := by
  rcases mem_binaryCube_iff.mp hx i with h | h <;> simp [h]

/-- Every coordinate of a binary vector has absolute value `1`. -/
theorem abs_eq_one_of_mem_binaryCube {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ binaryCube n) (i : Fin n) : |x i| = 1 := by
  rcases mem_binaryCube_iff.mp hx i with h | h <;> simp [h]

/-- Negating a binary vector yields a binary vector. -/
theorem neg_mem_binaryCube {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ binaryCube n) :
    -x ∈ binaryCube n := by
  intro i
  rcases mem_binaryCube_iff.mp hx i with h | h
  · right; change -(x i) = -1; rw [h]
  · left; change -(x i) = 1; rw [h]; ring

/-- The all-ones vector `(1, ..., 1)` in `EuclideanSpace ℝ (Fin n)`. -/
@[expose] def allOnes (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))

@[simp]
theorem allOnes_apply (n : ℕ) (i : Fin n) : allOnes n i = 1 := rfl

/-- The all-ones vector belongs to `{-1, 1}^n`. -/
theorem allOnes_mem_binaryCube (n : ℕ) : allOnes n ∈ binaryCube n :=
  fun _ ↦ Or.inl rfl

/-- The all-negative-ones vector `(-1, ..., -1)` in `EuclideanSpace ℝ (Fin n)`. -/
@[expose] def allNegOnes (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun _ : Fin n ↦ (-1 : ℝ))

@[simp]
theorem allNegOnes_apply (n : ℕ) (i : Fin n) : allNegOnes n i = -1 := rfl

/-- The all-negative-ones vector belongs to `{-1, 1}^n`. -/
theorem allNegOnes_mem_binaryCube (n : ℕ) : allNegOnes n ∈ binaryCube n :=
  fun _ ↦ Or.inr rfl

/-- Map a Boolean vector `Fin n → Bool` to its `{-1, 1}^n` Euclidean encoding. -/
@[expose] def boolToBinary (b : Fin n → Bool) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ if b i then (1 : ℝ) else -1)

@[simp]
theorem boolToBinary_apply (b : Fin n → Bool) (i : Fin n) :
    boolToBinary b i = if b i then (1 : ℝ) else -1 := rfl

/-- `boolToBinary` is injective. -/
theorem boolToBinary_injective : Injective (boolToBinary (n := n)) := by
  intro b₁ b₂ h
  funext i
  have hi : boolToBinary b₁ i = boolToBinary b₂ i :=
    congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) h
  cases hb₁ : b₁ i <;> cases hb₂ : b₂ i <;> simp [hb₁, hb₂] at hi ⊢ <;> norm_num at hi

/-- The finite set of all binary vectors `{-1, 1}^n`. -/
@[expose] def binaryCubeFinset (n : ℕ) : Finset (EuclideanSpace ℝ (Fin n)) :=
  Finset.univ.image boolToBinary

/-- `binaryCubeFinset n` is nonempty for every `n`. -/
theorem binaryCubeFinset_nonempty (n : ℕ) : (binaryCubeFinset n).Nonempty :=
  ⟨boolToBinary (fun _ ↦ true), mem_image_of_mem _ (mem_univ _)⟩

/-- Membership in `binaryCubeFinset n` coincides with membership in `binaryCube n`. -/
@[simp]
theorem mem_binaryCubeFinset_iff {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ binaryCubeFinset n ↔ x ∈ binaryCube n := by
  classical
  constructor
  · intro hx
    rcases mem_image.mp hx with ⟨b, _, rfl⟩
    intro i
    cases hb : b i <;> simp [hb]
  · intro hx
    refine mem_image.mpr ⟨fun i ↦ decide (x i = 1), mem_univ _, ?_⟩
    ext i
    rcases mem_binaryCube_iff.mp hx i with h | h
    · simp [h]
    · simp [h]; norm_num

/-- The set coercion of `binaryCubeFinset n` is `binaryCube n`. -/
@[simp]
theorem coe_binaryCubeFinset (n : ℕ) : (binaryCubeFinset n : Set (EuclideanSpace ℝ (Fin n))) =
    binaryCube n := by
  ext x
  exact mem_binaryCubeFinset_iff

/-- The binary hypercube `{-1, 1}^n` has cardinality `2 ^ n`. -/
theorem card_binaryCubeFinset (n : ℕ) : (binaryCubeFinset n).card = 2 ^ n := by
  rw [binaryCubeFinset, card_image_of_injective _ boolToBinary_injective, card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- The binary hypercube `{-1, 1}^n` is finite. -/
theorem finite_binaryCube (n : ℕ) : (binaryCube n).Finite := by
  rw [← coe_binaryCubeFinset]
  exact (binaryCubeFinset n).finite_toSet

/-- Maximum value of `f` over the binary hypercube `{-1, 1}^n`. -/
@[expose] def fMax (f : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  (binaryCubeFinset n).sup' (binaryCubeFinset_nonempty n) f

/-- Minimum value of `f` over the binary hypercube `{-1, 1}^n`. -/
@[expose] def fMin (f : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  (binaryCubeFinset n).inf' (binaryCubeFinset_nonempty n) f

/-- Every binary vector satisfies `f x ≤ fMax f`. -/
theorem le_fMax (f : EuclideanSpace ℝ (Fin n) → ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ binaryCube n) : f x ≤ fMax f :=
  Finset.le_sup' f (mem_binaryCubeFinset_iff.mpr hx)

/-- Every binary vector satisfies `fMin f ≤ f x`. -/
theorem fMin_le (f : EuclideanSpace ℝ (Fin n) → ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ binaryCube n) : fMin f ≤ f x :=
  Finset.inf'_le f (mem_binaryCubeFinset_iff.mpr hx)

/-- `fMin f ≤ fMax f` for every objective `f`. -/
theorem fMin_le_fMax (f : EuclideanSpace ℝ (Fin n) → ℝ) : fMin f ≤ fMax f :=
  (fMin_le f (allOnes_mem_binaryCube n)).trans (le_fMax f (allOnes_mem_binaryCube n))

/-- `fMax f` is attained at some binary vector. -/
theorem exists_eq_fMax (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∃ x ∈ binaryCube n, f x = fMax f := by
  obtain ⟨x, hx, hfx⟩ := Finset.exists_mem_eq_sup' (binaryCubeFinset_nonempty n) f
  exact ⟨x, mem_binaryCubeFinset_iff.mp hx, hfx.symm⟩

/-- `fMin f` is attained at some binary vector. -/
theorem exists_eq_fMin (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∃ x ∈ binaryCube n, f x = fMin f := by
  obtain ⟨x, hx, hfx⟩ := Finset.exists_mem_eq_inf' (binaryCubeFinset_nonempty n) f
  exact ⟨x, mem_binaryCubeFinset_iff.mp hx, hfx.symm⟩

/-- Upper bound on `fMax f` from a uniform upper bound on `{-1, 1}^n`. -/
theorem fMax_le_of_forall {f : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ}
    (hM : ∀ x ∈ binaryCube n, f x ≤ M) : fMax f ≤ M :=
  (Finset.sup'_le_iff _ _).mpr fun x hx ↦ hM x (mem_binaryCubeFinset_iff.mp hx)

/-- Lower bound on `fMin f` from a uniform lower bound on `{-1, 1}^n`. -/
theorem le_fMin_of_forall {f : EuclideanSpace ℝ (Fin n) → ℝ} {m : ℝ}
    (hm : ∀ x ∈ binaryCube n, m ≤ f x) : m ≤ fMin f :=
  (Finset.le_inf'_iff _ _).mpr fun x hx ↦ hm x (mem_binaryCubeFinset_iff.mp hx)

/-- Feasible set `Ω_r` for binary optimization: `none` corresponds to the unconstrained problem
`r = -1` (`Ω_{-1} = {-1, 1}^n`), and `some k` corresponds to the cardinality-constrained problem
`r = k ∈ ℕ` (`Ω_k = {x ∈ {-1, 1}^n | ∑ i, x i = 2k - n}`). -/
@[expose] def omegaSet (n : ℕ) : Option ℕ → Set (EuclideanSpace ℝ (Fin n))
  | none => binaryCube n
  | some k => {x ∈ binaryCube n | ∑ i, x i = 2 * (k : ℝ) - (n : ℝ)}

@[simp]
theorem omegaSet_none (n : ℕ) : omegaSet n none = binaryCube n := rfl

@[simp]
theorem omegaSet_some (n k : ℕ) :
    omegaSet n (some k) = {x ∈ binaryCube n | ∑ i, x i = 2 * (k : ℝ) - (n : ℝ)} := rfl

/-- Every constraint set `Ω_r` is a subset of `{-1, 1}^n`. -/
theorem omegaSet_subset_binaryCube (n : ℕ) (r : Option ℕ) : omegaSet n r ⊆ binaryCube n := by
  cases r with
  | none => exact Subset.rfl
  | some k => exact fun _ hx ↦ hx.1

/-- Every constraint set `Ω_r` is a subset of `[-1, 1]^n`. -/
theorem omegaSet_subset_unitCube (n : ℕ) (r : Option ℕ) : omegaSet n r ⊆ unitCube n :=
  (omegaSet_subset_binaryCube n r).trans (binaryCube_subset_unitCube n)

/-- Every constraint set `Ω_r` is finite. -/
theorem finite_omegaSet (n : ℕ) (r : Option ℕ) : (omegaSet n r).Finite :=
  (finite_binaryCube n).subset (omegaSet_subset_binaryCube n r)

/-- For any binary vector `x ∈ {-1, 1}^n`, the coordinate sum equals twice the number of `+1`
entries minus `n`. -/
theorem sum_eq_two_mul_card_ones_sub {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ binaryCube n) :
    ∑ i, x i = 2 * ((Finset.univ.filter fun i ↦ x i = 1).card : ℝ) - (n : ℝ) := by
  classical
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
    (fun i ↦ x i = 1) (fun i ↦ x i)
  have hpos : ∑ i ∈ Finset.univ.filter (fun i ↦ x i = 1), x i =
      ((Finset.univ.filter fun i ↦ x i = 1).card : ℝ) := by
    calc ∑ i ∈ Finset.univ.filter (fun i ↦ x i = 1), x i
        = ∑ _i ∈ Finset.univ.filter (fun i ↦ x i = 1), (1 : ℝ) :=
          Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2
      _ = ((Finset.univ.filter fun i ↦ x i = 1).card : ℝ) := by simp
  have hneg : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ x i = 1), x i =
      -((Finset.univ.filter fun i ↦ ¬ x i = 1).card : ℝ) := by
    calc ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ x i = 1), x i
        = ∑ _i ∈ Finset.univ.filter (fun i ↦ ¬ x i = 1), (-1 : ℝ) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rcases mem_binaryCube_iff.mp hx i with h1 | hm1
          · exact absurd h1 (Finset.mem_filter.mp hi).2
          · exact hm1
      _ = -((Finset.univ.filter fun i ↦ ¬ x i = 1).card : ℝ) := by simp
  have hcard : (Finset.univ.filter fun i ↦ x i = 1).card +
      (Finset.univ.filter fun i ↦ ¬ x i = 1).card = n := by
    have h1 := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
      (fun i ↦ x i = 1) (fun _ ↦ (1 : ℕ))
    simpa using h1
  have hcardR : ((Finset.univ.filter fun i ↦ x i = 1).card : ℝ) +
      ((Finset.univ.filter fun i ↦ ¬ x i = 1).card : ℝ) = (n : ℝ) := by
    exact_mod_cast hcard
  linarith

/-- A binary vector lies in `Ω_k` if and only if it has exactly `k` coordinates equal to `1`. -/
theorem mem_omegaSet_some_iff_card_ones {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ binaryCube n)
    (k : ℕ) :
    x ∈ omegaSet n (some k) ↔ (Finset.univ.filter fun i ↦ x i = 1).card = k := by
  classical
  rw [omegaSet_some, Set.mem_ofPred_eq, and_iff_right hx, sum_eq_two_mul_card_ones_sub hx]
  constructor
  · intro h
    have hR : ((Finset.univ.filter fun i ↦ x i = 1).card : ℝ) = (k : ℝ) := by linarith
    exact_mod_cast hR
  · intro h
    rw [h]

/-- `Ω_k` is nonempty if and only if `k ≤ n`. -/
theorem omegaSet_some_nonempty_iff (n k : ℕ) : (omegaSet n (some k)).Nonempty ↔ k ≤ n := by
  classical
  constructor
  · rintro ⟨x, hx⟩
    have hk := (mem_omegaSet_some_iff_card_ones hx.1 k).mp hx
    rw [← hk]
    calc (Finset.univ.filter fun i ↦ x i = 1).card
        ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
      _ = n := by simp
  · intro hkn
    let x : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 (fun i : Fin n ↦ if i.1 < k then (1 : ℝ) else -1)
    have hxbin : x ∈ binaryCube n := by
      intro i
      change (if i.1 < k then (1 : ℝ) else -1) = 1 ∨ (if i.1 < k then (1 : ℝ) else -1) = -1
      split_ifs <;> simp
    refine ⟨x, (mem_omegaSet_some_iff_card_ones hxbin k).mpr ?_⟩
    have hfilt : (Finset.univ.filter fun i : Fin n ↦ x i = 1) =
        Finset.univ.filter (fun i : Fin n ↦ i.1 < k) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change (if i.1 < k then (1 : ℝ) else -1) = 1 ↔ i.1 < k
      split_ifs with h <;> norm_num [h]
    rw [hfilt]
    have hbij : (Finset.univ.filter fun i : Fin n ↦ i.1 < k).card =
        (Finset.univ : Finset (Fin k)).card := by
      refine Finset.card_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · intro a _ b _ hab
        exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) hab)
      · intro j _
        exact ⟨⟨j.1, lt_of_lt_of_le j.2 hkn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩
    simpa using hbij

end Domains

/-! ### Entrywise matrix/vector norms and the binary sign function -/

section NormsAndSign

variable {n m : ℕ}

/-- The entrywise `1`-norm `‖A‖₁ = ∑ i, ∑ j, |A i j|` of a real matrix. -/
@[expose] def entrywiseL1Norm (A : Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  ∑ i, ∑ j, |A i j|

/-- The entrywise `1`-norm of a matrix is nonnegative. -/
theorem entrywiseL1Norm_nonneg (A : Matrix (Fin n) (Fin m) ℝ) : 0 ≤ entrywiseL1Norm A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- The `1`-norm `‖c‖₁ = ∑ i, |c i|` of a vector in `EuclideanSpace ℝ (Fin n)`. -/
@[expose] def vecL1Norm (c : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i, |c i|

/-- The `1`-norm of a vector is nonnegative. -/
theorem vecL1Norm_nonneg (c : EuclideanSpace ℝ (Fin n)) : 0 ≤ vecL1Norm c :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Squared Frobenius norm `‖A‖_F² = ∑ i, ∑ j, (A i j)^2` of a real matrix. -/
@[expose] def frobeniusNormSq (A : Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  ∑ i, ∑ j, (A i j) ^ 2

/-- Definitional unfolding of `frobeniusNormSq`. -/
theorem frobeniusNormSq_def (A : Matrix (Fin n) (Fin m) ℝ) :
    frobeniusNormSq A = ∑ i, ∑ j, (A i j) ^ 2 := rfl

/-- The squared Frobenius norm is nonnegative. -/
theorem frobeniusNormSq_nonneg (A : Matrix (Fin n) (Fin m) ℝ) : 0 ≤ frobeniusNormSq A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The Frobenius norm `‖A‖_F = √(∑ i, ∑ j, (A i j)^2)` of a real matrix. -/
@[expose] def frobeniusNorm (A : Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  Real.sqrt (frobeniusNormSq A)

/-- The Frobenius norm is nonnegative. -/
theorem frobeniusNorm_nonneg (A : Matrix (Fin n) (Fin m) ℝ) : 0 ≤ frobeniusNorm A :=
  Real.sqrt_nonneg _

/-- Squaring `frobeniusNorm A` recovers `frobeniusNormSq A`. -/
@[simp]
theorem sq_frobeniusNorm (A : Matrix (Fin n) (Fin m) ℝ) :
    frobeniusNorm A ^ 2 = frobeniusNormSq A :=
  Real.sq_sqrt (frobeniusNormSq_nonneg A)

/-- The binary sign function `sgn(t) = 1` for `t ≥ 0` and `-1` for `t < 0`. -/
@[expose] def binarySign (t : ℝ) : ℝ :=
  if 0 ≤ t then 1 else -1

@[simp]
theorem binarySign_of_nonneg {t : ℝ} (ht : 0 ≤ t) : binarySign t = 1 := by
  simp [binarySign, ht]

@[simp]
theorem binarySign_of_neg {t : ℝ} (ht : t < 0) : binarySign t = -1 := by
  simp [binarySign, not_le.mpr ht]

/-- `binarySign t` is always `1` or `-1`. -/
theorem binarySign_mem (t : ℝ) : binarySign t = 1 ∨ binarySign t = -1 := by
  by_cases ht : 0 ≤ t
  · left; exact binarySign_of_nonneg ht
  · right; exact binarySign_of_neg (lt_of_not_ge ht)

/-- For every real `t`, `t * binarySign t = |t|`. -/
@[simp]
theorem mul_binarySign_eq_abs (t : ℝ) : t * binarySign t = |t| := by
  by_cases ht : 0 ≤ t
  · rw [binarySign_of_nonneg ht, mul_one, abs_of_nonneg ht]
  · have hlt : t < 0 := lt_of_not_ge ht
    rw [binarySign_of_neg hlt, mul_neg_one, abs_of_neg hlt]

/-- Element-wise binary sign of a vector in `EuclideanSpace ℝ (Fin n)`. -/
@[expose] def binarySignVec (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ binarySign (v i))

@[simp]
theorem binarySignVec_apply (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    binarySignVec v i = binarySign (v i) := rfl

/-- `binarySignVec v` always belongs to `{-1, 1}^n`. -/
theorem binarySignVec_mem_binaryCube (v : EuclideanSpace ℝ (Fin n)) :
    binarySignVec v ∈ binaryCube n :=
  fun i ↦ binarySign_mem (v i)

end NormsAndSign

/-! ### Principal coordinates and the Signed Gradient Method (SGM) -/

section PrincipalAndSGM

variable {n : ℕ}

/-- Definition 1: coordinate `i` is an `L`-principal coordinate of `x` for `f` if
`x_i * ∇_i f(x) ≥ L`. -/
@[expose] def IsPrincipalCoord (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) : Prop :=
  L ≤ x i * (∇ f x) i

/-- Definitional unfolding of `IsPrincipalCoord`. -/
theorem isPrincipalCoord_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    IsPrincipalCoord f L x i = (L ≤ x i * (∇ f x) i) := rfl

@[simp, grind =]
theorem isPrincipalCoord_iff {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {i : Fin n} :
    IsPrincipalCoord f L x i ↔ L ≤ x i * (∇ f x) i := Iff.rfl

/-- Linear surrogate `f̂_x(y) = f(x) + ⟪∇ f(x), y - x⟫` at `x`. -/
@[expose] def linearSurrogate (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  f x + ⟪∇ f x, y - x⟫

/-- One iteration of the Signed Gradient Method (SGM): `x ↦ -sgn(∇ f(x))`. -/
@[expose] def sgmStep (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  -binarySignVec (∇ f x)

/-- The `k`-th iterate of SGM starting from `x₀`. -/
@[expose] def sgmIter (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (sgmStep f)^[k] x₀

@[simp]
theorem sgmIter_zero (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    sgmIter f x₀ 0 = x₀ := rfl

@[simp]
theorem sgmIter_succ (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    sgmIter f x₀ (k + 1) = sgmStep f (sgmIter f x₀ k) :=
  iterate_succ_apply' (sgmStep f) k x₀

/-- Every SGM step lies in `{-1, 1}^n`. -/
theorem sgmStep_mem_binaryCube (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : sgmStep f x ∈ binaryCube n :=
  neg_mem_binaryCube (binarySignVec_mem_binaryCube (∇ f x))

/-- Every SGM iterate from a binary initialization lies in `{-1, 1}^n`. -/
theorem sgmIter_mem_binaryCube (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ binaryCube n) :
    ∀ k, sgmIter f x₀ k ∈ binaryCube n
  | 0 => hx₀
  | k + 1 => by
      rw [sgmIter_succ]
      exact sgmStep_mem_binaryCube f _

/-- `-sgn(∇ f(x))` minimizes the linear surrogate `linearSurrogate f x` over `{-1, 1}^n`. -/
theorem sgmStep_minimizes_linearSurrogate (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ binaryCube n) :
    linearSurrogate f x (sgmStep f x) ≤ linearSurrogate f x y := by
  simp only [linearSurrogate, add_le_add_iff_left]
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hs : (sgmStep f x - x) i = -binarySign ((∇ f x) i) - x i := rfl
  have hyi : (y - x) i = y i - x i := rfl
  change ((sgmStep f x - x) i) * (∇ f x) i ≤ ((y - x) i) * (∇ f x) i
  rw [hs, hyi]
  have hbound : -((∇ f x) i * binarySign ((∇ f x) i)) ≤ y i * (∇ f x) i := by
    rw [mul_binarySign_eq_abs]
    rcases mem_binaryCube_iff.mp hy i with h1 | hm1
    · rw [h1, one_mul]; exact neg_abs_le _
    · rw [hm1, neg_one_mul]; exact neg_le_neg (le_abs_self _)
  linarith

end PrincipalAndSGM

/-! ### Empirical thresholds, top-`m` selection, and DPCD (Algorithm 1) -/

section DPCDAlgorithm

variable {n : ℕ}

/-- Empirical positive threshold `L₁` from Eq. (7): the mean of positive partial derivatives of `f`
at `x`, or `0` when no partial derivative is positive. -/
@[expose] def empiricalPosThreshold (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  let s := Finset.univ.filter fun i : Fin n ↦ 0 < (∇ f x) i
  (∑ i ∈ s, (∇ f x) i) / (s.card : ℝ)

/-- Empirical negative threshold `L₂` from Eq. (7): the mean of `-∇_i f(x)` over negative partial
derivatives of `f` at `x`, or `0` when no partial derivative is negative. -/
@[expose] def empiricalNegThreshold (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  let s := Finset.univ.filter fun i : Fin n ↦ (∇ f x) i < 0
  (-(∑ i ∈ s, (∇ f x) i)) / (s.card : ℝ)

/-- `empiricalPosThreshold f x` is nonnegative. -/
theorem empiricalPosThreshold_nonneg (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ empiricalPosThreshold f x := by
  refine div_nonneg ?_ (Nat.cast_nonneg _)
  exact Finset.sum_nonneg fun i hi ↦ (Finset.mem_filter.mp hi).2.le

/-- `empiricalNegThreshold f x` is nonnegative. -/
theorem empiricalNegThreshold_nonneg (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ empiricalNegThreshold f x := by
  refine div_nonneg ?_ (Nat.cast_nonneg _)
  rw [neg_nonneg]
  exact Finset.sum_nonpos fun i hi ↦ (Finset.mem_filter.mp hi).2.le

/-- Positive principal coordinate set `S^{k+} = {i | ∇_i f(x) > α₁ L₁ ∧ x_i = 1}`. -/
@[expose] def posPrincipalSet (f : EuclideanSpace ℝ (Fin n) → ℝ) (L₁ α₁ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ α₁ * L₁ < (∇ f x) i ∧ x i = 1

/-- Negative principal coordinate set `S^{k-} = {i | ∇_i f(x) < -α₂ L₂ ∧ x_i = -1}`. -/
@[expose] def negPrincipalSet (f : EuclideanSpace ℝ (Fin n) → ℝ) (L₂ α₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ (∇ f x) i < -(α₂ * L₂) ∧ x i = -1

@[simp]
theorem mem_posPrincipalSet {f : EuclideanSpace ℝ (Fin n) → ℝ} {L₁ α₁ : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {i : Fin n} :
    i ∈ posPrincipalSet f L₁ α₁ x ↔ α₁ * L₁ < (∇ f x) i ∧ x i = 1 := by
  simp [posPrincipalSet]

@[simp]
theorem mem_negPrincipalSet {f : EuclideanSpace ℝ (Fin n) → ℝ} {L₂ α₂ : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {i : Fin n} :
    i ∈ negPrincipalSet f L₂ α₂ x ↔ (∇ f x) i < -(α₂ * L₂) ∧ x i = -1 := by
  simp [negPrincipalSet]

/-- `S^{k+}` and `S^{k-}` are always disjoint since `1 ≠ -1`. -/
theorem disjoint_posPrincipalSet_negPrincipalSet (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (L₁ L₂ α₁ α₂ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Disjoint (posPrincipalSet f L₁ α₁ x) (negPrincipalSet f L₂ α₂ x) := by
  rw [Finset.disjoint_left]
  intro i hpos hneg
  have h1 : x i = 1 := (mem_posPrincipalSet.mp hpos).2
  have hm1 : x i = -1 := (mem_negPrincipalSet.mp hneg).2
  linarith

/-- Total descending-score comparator on `Fin n` (breaking ties by ascending index). -/
@[expose] def descScoreRel (score : Fin n → ℝ) (i j : Fin n) : Prop :=
  score j < score i ∨ (score i = score j ∧ i ≤ j)

/-- Totality of `descScoreRel`. -/
instance instStdTotalDescScoreRel (score : Fin n → ℝ) :
    Std.Total (descScoreRel score) where
  total i j := by
    rcases lt_trichotomy (score i) (score j) with hlt | heq | hgt
    · exact Or.inr (Or.inl hlt)
    · rcases le_total i j with hij | hji
      · exact Or.inl (Or.inr ⟨heq, hij⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, hji⟩)
    · exact Or.inl (Or.inl hgt)

/-- Transitivity of `descScoreRel`. -/
instance instIsTransDescScoreRel (score : Fin n → ℝ) :
    IsTrans (Fin n) (descScoreRel score) where
  trans i j k hij hjk := by
    rcases hij with h1 | ⟨he1, hl1⟩ <;> rcases hjk with h2 | ⟨he2, hl2⟩
    · exact Or.inl (lt_trans h2 h1)
    · exact Or.inl (he2 ▸ h1)
    · exact Or.inl (he1.symm ▸ h2)
    · exact Or.inr ⟨he1.trans he2, le_trans hl1 hl2⟩

/-- Antisymmetry of `descScoreRel`. -/
instance instStdAntisymmDescScoreRel (score : Fin n → ℝ) :
    Std.Antisymm (descScoreRel score) where
  antisymm i j hij hji := by
    rcases hij with h1 | ⟨he1, hl1⟩ <;> rcases hji with h2 | ⟨he2, hl2⟩
    · exact absurd (lt_trans h1 h2) (lt_irrefl _)
    · exact absurd (he2 ▸ h1) (lt_irrefl _)
    · exact absurd (he1 ▸ h2) (lt_irrefl _)
    · exact le_antisymm hl1 hl2

private theorem score_ge_of_descScoreRel {score : Fin n → ℝ} {i j : Fin n}
    (h : descScoreRel score i j) : score j ≤ score i := by
  rcases h with hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact heq.ge

/-- Select the `min m s.card` elements of `s` with the largest values of `score`
(breaking ties canonically by ascending index). -/
@[expose] def topK (score : Fin n → ℝ) (s : Finset (Fin n)) (m : ℕ) : Finset (Fin n) :=
  ((@Finset.sort _ s (descScoreRel score) (Classical.decRel _) _ _ _).take m).toFinset

/-- `topK score s m` is a subset of `s`. -/
theorem topK_subset (score : Fin n → ℝ) (s : Finset (Fin n)) (m : ℕ) :
    topK score s m ⊆ s := by
  classical
  intro i hi
  rw [topK, List.mem_toFinset] at hi
  exact (@Finset.mem_sort _ s (descScoreRel score) (Classical.decRel _) _ _ _ i).mp
    (List.mem_of_mem_take hi)

/-- `topK score s m` has cardinality `min m s.card`. -/
theorem card_topK (score : Fin n → ℝ) (s : Finset (Fin n)) (m : ℕ) :
    (topK score s m).card = min m s.card := by
  classical
  have hnodup : ((@Finset.sort _ s (descScoreRel score) (Classical.decRel _) _ _ _).take m).Nodup :=
    (@Finset.sort_nodup _ s (descScoreRel score) (Classical.decRel _) _ _ _).take
  rw [topK, List.toFinset_card_of_nodup hnodup, List.length_take,
    @Finset.length_sort _ s (descScoreRel score) (Classical.decRel _) _ _ _]

/-- Every element chosen by `topK` has score at least as large as every unchosen element of `s`. -/
theorem topK_ge_of_not_mem (score : Fin n → ℝ) (s : Finset (Fin n)) (m : ℕ)
    {i j : Fin n} (hi : i ∈ topK score s m) (hj : j ∈ s) (hj_not : j ∉ topK score s m) :
    score j ≤ score i := by
  classical
  set L := @Finset.sort _ s (descScoreRel score) (Classical.decRel _) _ _ _ with hL
  have hpair : L.Pairwise (descScoreRel score) :=
    @Finset.pairwise_sort _ s (descScoreRel score) (Classical.decRel _) _ _ _
  have hi_take : i ∈ L.take m := List.mem_toFinset.mp hi
  have hj_mem : j ∈ L :=
    (@Finset.mem_sort _ s (descScoreRel score) (Classical.decRel _) _ _ _ j).mpr hj
  have hj_not_take : j ∉ L.take m := fun h ↦ hj_not (List.mem_toFinset.mpr h)
  rw [List.mem_iff_getElem] at hi_take hj_mem
  obtain ⟨a, ha_lt, ha_eq⟩ := hi_take
  obtain ⟨b, hb_lt, hb_eq⟩ := hj_mem
  have ha_m : a < m := lt_of_lt_of_le ha_lt (List.length_take_le (i := m) (l := L))
  have ha_L : a < L.length := lt_of_lt_of_le ha_lt (by simp)
  have ha_eq' : L[a] = i := by simpa [List.getElem_take] using ha_eq
  have hm_le_b : m ≤ b := by
    by_contra hlt
    push Not at hlt
    have hb_take : b < (L.take m).length := by
      rw [List.length_take]
      exact lt_min hlt hb_lt
    have : j ∈ L.take m := by
      rw [List.mem_iff_getElem]
      exact ⟨b, hb_take, by simpa [List.getElem_take] using hb_eq⟩
    exact hj_not_take this
  have hab : a < b := lt_of_lt_of_le ha_m hm_le_b
  have hrel : descScoreRel score L[a] L[b] :=
    (List.pairwise_iff_getElem.mp hpair) a b ha_L hb_lt hab
  rw [ha_eq', hb_eq] at hrel
  exact score_ge_of_descScoreRel hrel

/-- The set of coordinate indices flipped by one DPCD principal-coordinate update (Algorithm 1). -/
@[expose] def dpcdFlipSet (f : EuclideanSpace ℝ (Fin n) → ℝ) (r : Option ℕ) (L₁ L₂ α₁ α₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Finset (Fin n) :=
  match r with
  | none => posPrincipalSet f L₁ α₁ x ∪ negPrincipalSet f L₂ α₂ x
  | some _ =>
      let Spos := posPrincipalSet f L₁ α₁ x
      let Sneg := negPrincipalSet f L₂ α₂ x
      let m := min Spos.card Sneg.card
      topK (fun i ↦ |(∇ f x) i|) Spos m ∪ topK (fun i ↦ |(∇ f x) i|) Sneg m

/-- Every flipped coordinate belongs to `S^{k+} ∪ S^{k-}`. -/
theorem dpcdFlipSet_subset (f : EuclideanSpace ℝ (Fin n) → ℝ) (r : Option ℕ)
    (L₁ L₂ α₁ α₂ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    dpcdFlipSet f r L₁ L₂ α₁ α₂ x ⊆
      posPrincipalSet f L₁ α₁ x ∪ negPrincipalSet f L₂ α₂ x := by
  cases r with
  | none => exact Finset.Subset.rfl
  | some k =>
      exact Finset.union_subset_union (topK_subset _ _ _) (topK_subset _ _ _)

/-- In the cardinality-constrained case `r = some k`, the flip set has size
`2 * min (#S^{k+}) (#S^{k-})`. -/
theorem card_dpcdFlipSet_some (f : EuclideanSpace ℝ (Fin n) → ℝ) (k : ℕ)
    (L₁ L₂ α₁ α₂ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (dpcdFlipSet f (some k) L₁ L₂ α₁ α₂ x).card =
      2 * min (posPrincipalSet f L₁ α₁ x).card (negPrincipalSet f L₂ α₂ x).card := by
  dsimp only [dpcdFlipSet]
  set Spos := posPrincipalSet f L₁ α₁ x
  set Sneg := negPrincipalSet f L₂ α₂ x
  set m := min Spos.card Sneg.card
  have hdisj : Disjoint (topK (fun i ↦ |(∇ f x) i|) Spos m)
      (topK (fun i ↦ |(∇ f x) i|) Sneg m) :=
    (disjoint_posPrincipalSet_negPrincipalSet f L₁ L₂ α₁ α₂ x).mono
      (topK_subset _ _ _) (topK_subset _ _ _)
  rw [Finset.card_union_of_disjoint hdisj, card_topK, card_topK,
    Nat.min_eq_left (Nat.min_le_left _ _), Nat.min_eq_left (Nat.min_le_right _ _), two_mul]

/-- One principal-coordinate update step of Algorithm 1 (DPCD). -/
@[expose] def dpcdStep (f : EuclideanSpace ℝ (Fin n) → ℝ) (r : Option ℕ) (L₁ L₂ α₁ α₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ if i ∈ dpcdFlipSet f r L₁ L₂ α₁ α₂ x then -x i else x i)

@[simp]
theorem dpcdStep_apply (f : EuclideanSpace ℝ (Fin n) → ℝ) (r : Option ℕ)
    (L₁ L₂ α₁ α₂ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    dpcdStep f r L₁ L₂ α₁ α₂ x i =
      if i ∈ dpcdFlipSet f r L₁ L₂ α₁ α₂ x then -x i else x i := rfl

/-- The `k`-th iterate of Algorithm 1 (DPCD without neighborhood search) starting from `x₀`. -/
@[expose] def dpcdIter (f : EuclideanSpace ℝ (Fin n) → ℝ) (r : Option ℕ) (L₁ L₂ α₁ α₂ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (dpcdStep f r L₁ L₂ α₁ α₂)^[k] x₀

@[simp]
theorem dpcdIter_zero (f : EuclideanSpace ℝ (Fin n) → ℝ) (r : Option ℕ)
    (L₁ L₂ α₁ α₂ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    dpcdIter f r L₁ L₂ α₁ α₂ x₀ 0 = x₀ := rfl

@[simp]
theorem dpcdIter_succ (f : EuclideanSpace ℝ (Fin n) → ℝ) (r : Option ℕ)
    (L₁ L₂ α₁ α₂ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    dpcdIter f r L₁ L₂ α₁ α₂ x₀ (k + 1) =
      dpcdStep f r L₁ L₂ α₁ α₂ (dpcdIter f r L₁ L₂ α₁ α₂ x₀ k) :=
  iterate_succ_apply' (dpcdStep f r L₁ L₂ α₁ α₂) k x₀

/-- A DPCD step preserves membership in `{-1, 1}^n`. -/
theorem dpcdStep_mem_binaryCube (f : EuclideanSpace ℝ (Fin n) → ℝ) (r : Option ℕ)
    (L₁ L₂ α₁ α₂ : ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ binaryCube n) :
    dpcdStep f r L₁ L₂ α₁ α₂ x ∈ binaryCube n := by
  intro i
  rw [dpcdStep_apply]
  split_ifs
  · rcases mem_binaryCube_iff.mp hx i with h | h
    · right; rw [h]
    · left; rw [h]; ring
  · exact mem_binaryCube_iff.mp hx i

/-- A DPCD step preserves membership in `Ω_r` for every `r : Option ℕ` (both unconstrained `r = -1`
and fixed cardinality `r = k ∈ ℕ`). -/
theorem dpcdStep_mem_omegaSet (f : EuclideanSpace ℝ (Fin n) → ℝ) (r : Option ℕ)
    (L₁ L₂ α₁ α₂ : ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ omegaSet n r) :
    dpcdStep f r L₁ L₂ α₁ α₂ x ∈ omegaSet n r := by
  cases r with
  | none =>
      exact dpcdStep_mem_binaryCube f none L₁ L₂ α₁ α₂ hx
  | some k =>
      refine ⟨dpcdStep_mem_binaryCube f (some k) L₁ L₂ α₁ α₂ hx.1, ?_⟩
      set Spos := posPrincipalSet f L₁ α₁ x
      set Sneg := negPrincipalSet f L₂ α₂ x
      set m := min Spos.card Sneg.card
      set Tpos := topK (fun i ↦ |(∇ f x) i|) Spos m
      set Tneg := topK (fun i ↦ |(∇ f x) i|) Sneg m
      have hTpos_sub : Tpos ⊆ Spos := topK_subset _ _ _
      have hTneg_sub : Tneg ⊆ Sneg := topK_subset _ _ _
      have hdisj : Disjoint Tpos Tneg :=
        (disjoint_posPrincipalSet_negPrincipalSet f L₁ L₂ α₁ α₂ x).mono hTpos_sub hTneg_sub
      have hcard_pos : Tpos.card = m := by
        rw [card_topK, Nat.min_eq_left (Nat.min_le_left _ _)]
      have hcard_neg : Tneg.card = m := by
        rw [card_topK, Nat.min_eq_left (Nat.min_le_right _ _)]
      have hflip : dpcdFlipSet f (some k) L₁ L₂ α₁ α₂ x = Tpos ∪ Tneg := rfl
      have hdiff : ∑ i, (dpcdStep f (some k) L₁ L₂ α₁ α₂ x i - x i) = 0 := by
        have hterm : ∀ i : Fin n, dpcdStep f (some k) L₁ L₂ α₁ α₂ x i - x i =
            if i ∈ Tpos ∪ Tneg then -(2 * x i) else 0 := by
          intro i
          rw [dpcdStep_apply, hflip]
          split_ifs <;> ring
        simp_rw [hterm]
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_union hdisj]
        have hsum_pos : ∑ i ∈ Tpos, -(2 * x i) = -2 * (m : ℝ) := by
          calc ∑ i ∈ Tpos, -(2 * x i)
              = ∑ _i ∈ Tpos, (-2 : ℝ) := by
                refine Finset.sum_congr rfl fun i hi ↦ ?_
                have hx1 : x i = 1 := (mem_posPrincipalSet.mp (hTpos_sub hi)).2
                rw [hx1]; ring
            _ = (Tpos.card : ℝ) * (-2 : ℝ) := by simp
            _ = -2 * (m : ℝ) := by rw [hcard_pos]; ring
        have hsum_neg : ∑ i ∈ Tneg, -(2 * x i) = 2 * (m : ℝ) := by
          calc ∑ i ∈ Tneg, -(2 * x i)
              = ∑ _i ∈ Tneg, (2 : ℝ) := by
                refine Finset.sum_congr rfl fun i hi ↦ ?_
                have hxm1 : x i = -1 := (mem_negPrincipalSet.mp (hTneg_sub hi)).2
                rw [hxm1]; ring
            _ = (Tneg.card : ℝ) * (2 : ℝ) := by simp
            _ = 2 * (m : ℝ) := by rw [hcard_neg]; ring
        rw [hsum_pos, hsum_neg]; ring
      rw [Finset.sum_sub_distrib] at hdiff
      linarith [hx.2]

/-- Every DPCD iterate preserves membership in `Ω_r`. -/
theorem dpcdIter_mem_omegaSet (f : EuclideanSpace ℝ (Fin n) → ℝ) (r : Option ℕ)
    (L₁ L₂ α₁ α₂ : ℝ) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ omegaSet n r) :
    ∀ k, dpcdIter f r L₁ L₂ α₁ α₂ x₀ k ∈ omegaSet n r
  | 0 => hx₀
  | k + 1 => by
      rw [dpcdIter_succ]
      exact dpcdStep_mem_omegaSet f r L₁ L₂ α₁ α₂ (dpcdIter_mem_omegaSet f r L₁ L₂ α₁ α₂ hx₀ k)

/-- Once two consecutive DPCD iterates coincide, all subsequent iterates stay constant. -/
theorem dpcdIter_eq_of_step_eq (f : EuclideanSpace ℝ (Fin n) → ℝ) (r : Option ℕ)
    (L₁ L₂ α₁ α₂ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) {T : ℕ}
    (hfix : dpcdIter f r L₁ L₂ α₁ α₂ x₀ (T + 1) = dpcdIter f r L₁ L₂ α₁ α₂ x₀ T) :
    ∀ j, T ≤ j → dpcdIter f r L₁ L₂ α₁ α₂ x₀ j = dpcdIter f r L₁ L₂ α₁ α₂ x₀ T := by
  intro j hj
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  induction d with
  | zero => simp
  | succ d ih =>
      rw [← add_assoc, dpcdIter_succ, ih (Nat.le_add_right T d), ← dpcdIter_succ, hfix]

/-- For `x ∈ {-1, 1}^n`, coordinate `i` changes in one DPCD step iff `i ∈ dpcdFlipSet`. -/
theorem dpcdStep_ne_iff_mem_flipSet (f : EuclideanSpace ℝ (Fin n) → ℝ) (r : Option ℕ)
    (L₁ L₂ α₁ α₂ : ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ binaryCube n) (i : Fin n) :
    dpcdStep f r L₁ L₂ α₁ α₂ x i ≠ x i ↔ i ∈ dpcdFlipSet f r L₁ L₂ α₁ α₂ x := by
  rw [dpcdStep_apply]
  by_cases hi : i ∈ dpcdFlipSet f r L₁ L₂ α₁ α₂ x
  · simp only [hi, ↓reduceIte, iff_true]
    rcases mem_binaryCube_iff.mp hx i with h | h <;> simp [h] <;> norm_num
  · simp [hi]

/-- For `x ∈ {-1, 1}^n`, a DPCD step moves iff the flip set is nonempty. -/
theorem dpcdStep_ne_iff_flipSet_nonempty (f : EuclideanSpace ℝ (Fin n) → ℝ) (r : Option ℕ)
    (L₁ L₂ α₁ α₂ : ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ binaryCube n) :
    dpcdStep f r L₁ L₂ α₁ α₂ x ≠ x ↔ (dpcdFlipSet f r L₁ L₂ α₁ α₂ x).Nonempty := by
  constructor
  · intro hne
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hne
    ext i
    rw [dpcdStep_apply, hemp]
    simp
  · rintro ⟨i, hi⟩ heq
    have := (dpcdStep_ne_iff_mem_flipSet f r L₁ L₂ α₁ α₂ hx i).mpr hi
    exact this (congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) heq)

/-- When the effective thresholds `α₁ L₁` and `α₂ L₂` are nonnegative, every flipped coordinate
satisfies `x^{k+1}_i = -sgn(∇_i f(x^k)) = -x^k_i` (Eq. (8)). -/
theorem dpcdStep_eq_neg_binarySign_of_mem_flipSet (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (r : Option ℕ) {L₁ L₂ α₁ α₂ : ℝ} (h1 : 0 ≤ α₁ * L₁) (h2 : 0 ≤ α₂ * L₂)
    {x : EuclideanSpace ℝ (Fin n)} {i : Fin n}
    (hi : i ∈ dpcdFlipSet f r L₁ L₂ α₁ α₂ x) :
    dpcdStep f r L₁ L₂ α₁ α₂ x i = -binarySign ((∇ f x) i) := by
  rw [dpcdStep_apply]
  simp only [hi, ↓reduceIte]
  rcases Finset.mem_union.mp (dpcdFlipSet_subset f r L₁ L₂ α₁ α₂ x hi) with hpos | hneg
  · obtain ⟨hgrad, hx1⟩ := mem_posPrincipalSet.mp hpos
    have hgt : 0 ≤ (∇ f x) i := le_of_lt (lt_of_le_of_lt h1 hgrad)
    rw [hx1, binarySign_of_nonneg hgt]
  · obtain ⟨hgrad, hxm1⟩ := mem_negPrincipalSet.mp hneg
    have hlt : (∇ f x) i < 0 := lt_of_lt_of_le hgrad (neg_nonpos.mpr h2)
    rw [hxm1, binarySign_of_neg hlt]

end DPCDAlgorithm

/-! ### Hamming distance, `m`-neighbors, and the `Fin 4` benchmark -/

section Neighbors

variable {n : ℕ}

/-- Hamming distance between two vectors in `EuclideanSpace ℝ (Fin n)`. -/
@[expose] def hammingDistVec (x y : EuclideanSpace ℝ (Fin n)) : ℕ :=
  hammingDist (fun i ↦ x i) (fun i ↦ y i)

/-- Definitional unfolding of `hammingDistVec`. -/
theorem hammingDistVec_def (x y : EuclideanSpace ℝ (Fin n)) :
    hammingDistVec x y = #{i : Fin n | x i ≠ y i} := rfl

/-- Unconstrained `m`-neighborhood `N_{-1}(x) = {y ∈ {-1, 1}^n | 0 < d_H(y, x) ≤ m}`. -/
@[expose] def neighborsUnconstrained (n m : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {y ∈ binaryCube n | 0 < hammingDistVec y x ∧ hammingDistVec y x ≤ m}

/-- Constrained `m`-neighborhood
`N(x) = {y ∈ {-1, 1}^n | 0 < d_H(y, x) ≤ 2m ∧ ∑ i, y_i = ∑ i, x_i}`. -/
@[expose] def neighborsConstrained (n m : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {y ∈ binaryCube n | 0 < hammingDistVec y x ∧ hammingDistVec y x ≤ 2 * m ∧ ∑ i, y i = ∑ i, x i}

/-- Constraint-indexed `m`-neighborhood: `N_{-1}(x)` for `r = none` and `N(x)` for `r = some k`. -/
@[expose] def neighbors (n : ℕ) (r : Option ℕ) (m : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  match r with
  | none => neighborsUnconstrained n m x
  | some _ => neighborsConstrained n m x

/-- Every `m`-neighbor of `x ∈ Ω_r` belongs to `Ω_r`. -/
theorem neighbors_subset_omegaSet {r : Option ℕ} {m : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ omegaSet n r) : neighbors n r m x ⊆ omegaSet n r := by
  cases r with
  | none => exact fun _ hy ↦ hy.1
  | some k => exact fun _ hy ↦ ⟨hy.1, hy.2.2.2.trans hx.2⟩

/-- Every `m`-neighborhood is finite. -/
theorem finite_neighbors (n : ℕ) (r : Option ℕ) (m : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    (neighbors n r m x).Finite := by
  cases r with
  | none => exact (finite_binaryCube n).subset fun _ hy ↦ hy.1
  | some k => exact (finite_binaryCube n).subset fun _ hy ↦ hy.1

/-- Constructor for concrete `Fin 4` vectors in `EuclideanSpace ℝ (Fin 4)`. -/
@[expose] def vec4 (a b c d : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![a, b, c, d]

@[simp]
theorem vec4_zero (a b c d : ℝ) : vec4 a b c d 0 = a := rfl

@[simp]
theorem vec4_one (a b c d : ℝ) : vec4 a b c d 1 = b := rfl

@[simp]
theorem vec4_two (a b c d : ℝ) : vec4 a b c d 2 = c := rfl

@[simp]
theorem vec4_three (a b c d : ℝ) : vec4 a b c d 3 = d := rfl

private theorem vec4_mem_binaryCube {a b c d : ℝ}
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1) (hd : d = 1 ∨ d = -1) :
    vec4 a b c d ∈ binaryCube 4 := by
  intro i
  fin_cases i <;> assumption

private theorem hammingDistVec_fin4 (x y : EuclideanSpace ℝ (Fin 4)) :
    hammingDistVec x y =
      (if x 0 ≠ y 0 then 1 else 0) + (if x 1 ≠ y 1 then 1 else 0) +
      (if x 2 ≠ y 2 then 1 else 0) + (if x 3 ≠ y 3 then 1 else 0) := by
  classical
  rw [hammingDistVec_def, Finset.card_filter, Fin.sum_univ_four]

private theorem eq_vec4_of_mem_binaryCube {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ binaryCube 4) :
    ∃ b0 b1 b2 b3 : Bool,
      y = vec4 (if b0 then 1 else -1) (if b1 then 1 else -1)
        (if b2 then 1 else -1) (if b3 then 1 else -1) := by
  refine ⟨decide (y 0 = 1), decide (y 1 = 1), decide (y 2 = 1), decide (y 3 = 1), ?_⟩
  ext i
  fin_cases i
  · rcases mem_binaryCube_iff.mp hy 0 with h | h <;> simp [h]
  · rcases mem_binaryCube_iff.mp hy 1 with h | h <;> simp [h]
  · rcases mem_binaryCube_iff.mp hy 2 with h | h <;> simp [h]
  · rcases mem_binaryCube_iff.mp hy 3 with h | h <;> simp [h]

/-- Concrete benchmark from Section 3.2: for `x = (1, -1, 1, 1)` and `m = 1`,
`N_{-1}(x) = {(-1,-1,1,1), (1,1,1,1), (1,-1,-1,1), (1,-1,1,-1)}`. -/
theorem neighborsUnconstrained_fin4_example :
    neighborsUnconstrained 4 1 (vec4 1 (-1) 1 1) =
      {vec4 (-1) (-1) 1 1, vec4 1 1 1 1, vec4 1 (-1) (-1) 1, vec4 1 (-1) 1 (-1)} := by
  ext y
  constructor
  · rintro ⟨hybin, hpos, hle⟩
    obtain ⟨b0, b1, b2, b3, rfl⟩ := eq_vec4_of_mem_binaryCube hybin
    rw [hammingDistVec_fin4] at hpos hle
    simp only [vec4_zero, vec4_one, vec4_two, vec4_three] at hpos hle
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3
    all_goals
      simp only [Bool.false_eq_true, ↓reduceIte] at hpos hle
      first | (norm_num at hpos; done) | (norm_num at hle; done) | simp
  · intro hy
    simp only [mem_insert_iff, mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl | rfl
    all_goals
      refine ⟨vec4_mem_binaryCube (by norm_num) (by norm_num) (by norm_num) (by norm_num), ?_, ?_⟩
      all_goals
        rw [hammingDistVec_fin4]
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three]
        norm_num

/-- Concrete benchmark from Section 3.2: for `x = (1, -1, 1, 1)` and `m = 1`,
`N(x) = {(-1,1,1,1), (1,1,-1,1), (1,1,1,-1)}`. -/
theorem neighborsConstrained_fin4_example :
    neighborsConstrained 4 1 (vec4 1 (-1) 1 1) =
      {vec4 (-1) 1 1 1, vec4 1 1 (-1) 1, vec4 1 1 1 (-1)} := by
  ext y
  constructor
  · rintro ⟨hybin, hpos, hle, hsum⟩
    obtain ⟨b0, b1, b2, b3, rfl⟩ := eq_vec4_of_mem_binaryCube hybin
    rw [hammingDistVec_fin4] at hpos hle
    rw [Fin.sum_univ_four, Fin.sum_univ_four] at hsum
    simp only [vec4_zero, vec4_one, vec4_two, vec4_three] at hpos hle hsum
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3
    all_goals
      simp only [Bool.false_eq_true, ↓reduceIte] at hpos hle hsum
      first | (norm_num at hpos; done) | (norm_num at hle; done) |
        (norm_num at hsum; done) | simp
  · intro hy
    simp only [mem_insert_iff, mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl
    all_goals
      refine ⟨vec4_mem_binaryCube (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        ?_, ?_, ?_⟩
      · rw [hammingDistVec_fin4]; simp only [vec4_zero, vec4_one, vec4_two, vec4_three]; norm_num
      · rw [hammingDistVec_fin4]; simp only [vec4_zero, vec4_one, vec4_two, vec4_three]; norm_num
      · rw [Fin.sum_univ_four, Fin.sum_univ_four]
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three]; norm_num

end Neighbors

end Papers.arxiv_1909_07079

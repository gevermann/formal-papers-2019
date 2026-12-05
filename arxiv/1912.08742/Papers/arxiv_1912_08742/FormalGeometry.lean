module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nima Moshayedi, Fabio Musio, "Computation
   of Kontsevich Weights of Connection and Curvature Graphs for Symplectic Poisson Structures",
   arXiv:1912.08742, https://arxiv.org/abs/1912.08742, DOI:
   https://doi.org/10.4310/ATMP.2021.v25.n5.a5. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.MvPowerSeries.Rename

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Data.Finsupp.WellFounded
import Mathlib.Data.Matrix.Block

/-!
# Formal Geometry, Classical Grothendieck Connection, and Cotangent Bundle Lift

Formal geometry foundations from Moshayedi and Musio (`arXiv:1912.08742v2`), Sections 1.2 and 3.5,
on `MvPowerSeries ι ℝ`, `MvPowerSeries.pderiv`, `Matrix` over `MvPowerSeries ι ℝ`, and
`ContDiff ℝ ⊤` on `ι → ℝ`.

## Main declarations

- **Iterated formal partial derivatives & fiber-degree bounds**: `iterPDeriv`, `iterPDeriv_nil`,
  `iterPDeriv_cons`, `iterPDeriv_append`, `pderiv_comm`, `iterPDeriv_perm`, `iterPDeriv_add`,
  `iterPDeriv_smul`, `iterPDeriv_C`, `HasFiberDegLeOne`, `HasFiberDegZero`,
  `HasFiberDegZero.le_one`, `HasFiberDegZero.mul`, `HasFiberDegZero.mul_le_one`,
  `HasFiberDegLeOne.add`, `HasFiberDegLeOne.neg`, `HasFiberDegLeOne.sum`, `HasFiberDegZero.inv`,
  `HasFiberDegLeOne.pderiv_nonP`, `HasFiberDegLeOne.pderiv_P`, `HasFiberDegZero.pderiv_P`,
  `iterPDeriv_eq_zero_of_hasFiberDegLeOne`.
- **Formal exponential maps & Grothendieck connection**: `FormalExpMap`, `stdFormalExpMap`,
  `quadraticFormalExpMap`, `fiberJacobian`, `constantCoeff_fiberJacobian`,
  `isUnit_det_fiberJacobian`, `fiberJacobianInv`, `fiberJacobianInv_mul`, `mul_fiberJacobianInv`,
  `constantCoeff_fiberJacobianInv`, `baseDeriv`, `grothendieckR`, `constantCoeff_grothendieckR`,
  `grothendieckConn`, `grothendieckConnDir`, `grothendieckConn_series`, `grothendieckConn_add`,
  `grothendieckConn_mul`, `grothendieckConn_C`, `polyPullback`, `grothendieckConn_polyPullback`,
  `constantCoeff_polyPullback`, `eq_zero_of_grothendieckConn_eq_zero`.
- **Darboux Poisson bivector & cotangent lift**: `darbouxPoisson`, `darbouxPoisson_skew`,
  `darbouxPoisson_inl_inl`, `darbouxPoisson_inr_inr`, `darbouxPoisson_ne_zero_iff`, `cotangentLift`,
  `cotangentLift_hasFiberDegZero_inl`, `cotangentLift_hasFiberDegLeOne`,
  `grothendieckR_cotangentLift_hasFiberDegLeOne`, `iterPDeriv_grothendieckR_cotangentLift_eq_zero`.

## Source correspondence

Corresponds to `Kontsevich_weights.tex` (`arXiv:1912.08742v2`):
- Section 1.2 (`\label{subsec:formal_geometry}`), Eqs. `(6)`–`(10)` (lines `706–741`):
  `FormalExpMap`, `fiberJacobian`, `grothendieckR`, `grothendieckConn`, `grothendieckConnDir`,
  `polyPullback`, `eq_zero_of_grothendieckConn_eq_zero`.
- Section 3.5 (cotangent lift, lines `1656–1668`): `darbouxPoisson`, `cotangentLift`,
  `grothendieckR_cotangentLift_hasFiberDegLeOne`, `iterPDeriv_grothendieckR_cotangentLift_eq_zero`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1912_08742

open scoped ContDiff

/-! ### Iterated formal partial derivatives and fiber-degree bounds -/

section IterPDeriv
variable {ι : Type*}

/-- Iterated formal partial derivative along a list of coordinate indices `l`. -/
def iterPDeriv (l : List ι) (σ : MvPowerSeries ι ℝ) : MvPowerSeries ι ℝ :=
  l.foldr (fun i acc ↦ MvPowerSeries.pderiv (R := ℝ) i acc) σ

@[simp] theorem iterPDeriv_nil (σ : MvPowerSeries ι ℝ) : iterPDeriv ([] : List ι) σ = σ := rfl
@[simp] theorem iterPDeriv_cons (i : ι) (l : List ι) (σ : MvPowerSeries ι ℝ) :
    iterPDeriv (i :: l) σ = MvPowerSeries.pderiv (R := ℝ) i (iterPDeriv l σ) := rfl

/-- Appending two derivative lists composes iterated partial derivatives. -/
theorem iterPDeriv_append (l₁ l₂ : List ι) (σ : MvPowerSeries ι ℝ) :
    iterPDeriv (l₁ ++ l₂) σ = iterPDeriv l₁ (iterPDeriv l₂ σ) := List.foldr_append

/-- Formal partial derivatives on `MvPowerSeries ι ℝ` commute. -/
theorem pderiv_comm (i j : ι) (σ : MvPowerSeries ι ℝ) :
    MvPowerSeries.pderiv (R := ℝ) i (MvPowerSeries.pderiv (R := ℝ) j σ) =
      MvPowerSeries.pderiv (R := ℝ) j (MvPowerSeries.pderiv (R := ℝ) i σ) := by
  classical
  ext α
  simp only [MvPowerSeries.coeff_pderiv, Finsupp.add_apply, Finsupp.single_apply]
  by_cases hij : i = j
  · subst hij; rfl
  · simp only [hij, Ne.symm hij, ↓reduceIte, add_zero]
    rw [add_right_comm α (Finsupp.single i 1) (Finsupp.single j 1), mul_right_comm]

/-- Iterated formal partial derivatives are invariant under list permutations. -/
theorem iterPDeriv_perm {l₁ l₂ : List ι} (h : l₁.Perm l₂) (σ : MvPowerSeries ι ℝ) :
    iterPDeriv l₁ σ = iterPDeriv l₂ σ := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [iterPDeriv_cons, ih]
  | swap _ _ _ => simp [iterPDeriv_cons, pderiv_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Iterated formal partial differentiation distributes over addition. -/
theorem iterPDeriv_add (l : List ι) (σ τ : MvPowerSeries ι ℝ) :
    iterPDeriv l (σ + τ) = iterPDeriv l σ + iterPDeriv l τ := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [iterPDeriv_cons, ih, map_add]

/-- Iterated formal partial differentiation commutes with scalar multiplication. -/
theorem iterPDeriv_smul (l : List ι) (c : ℝ) (σ : MvPowerSeries ι ℝ) :
    iterPDeriv l (c • σ) = c • iterPDeriv l σ := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [iterPDeriv_cons, ih, Derivation.map_smul]

/-- Every nonempty iterated formal partial derivative annihilates constant power series. -/
theorem iterPDeriv_C {l : List ι} (hl : l ≠ []) (c : ℝ) :
    iterPDeriv l (MvPowerSeries.C c) = 0 := by
  induction l with
  | nil => exact (hl rfl).elim
  | cons i l ih =>
    cases l with
    | nil => simp [iterPDeriv_cons]
    | cons j l' => simp [iterPDeriv_cons, ih (List.cons_ne_nil j l')]
end IterPDeriv

section FiberDeg
variable {ι : Type*} [Fintype ι]

/-- Total degree at most `1` in the `P`-marked fiber variables. -/
def HasFiberDegLeOne (P : ι → Bool) (σ : MvPowerSeries ι ℝ) : Prop :=
  ∀ α : ι →₀ ℕ, 2 ≤ (∑ i : ι, if P i then α i else 0) → MvPowerSeries.coeff α σ = 0

/-- Degree `0` in the `P`-marked fiber variables. -/
def HasFiberDegZero (P : ι → Bool) (σ : MvPowerSeries ι ℝ) : Prop :=
  ∀ α : ι →₀ ℕ, 1 ≤ (∑ i : ι, if P i then α i else 0) → MvPowerSeries.coeff α σ = 0

private lemma fiberDeg_add (P : ι → Bool) (α β : ι →₀ ℕ) :
    (∑ i : ι, if P i then (α + β) i else 0) =
      (∑ i : ι, if P i then α i else 0) + (∑ i : ι, if P i then β i else 0) := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by cases P i <;> simp

private lemma fiberDeg_single (P : ι → Bool) (i : ι) :
    (∑ j : ι, if P j then (Finsupp.single i 1) j else 0) = if P i then 1 else 0 := by
  classical
  refine (Finset.sum_eq_single i (fun j _ hji ↦ by simp [Finsupp.single_eq_of_ne hji])
    (fun hi ↦ (hi (Finset.mem_univ i)).elim)).trans (by simp)

private lemma fiberDeg_add_single (P : ι → Bool) (α : ι →₀ ℕ) (i : ι) :
    (∑ j : ι, if P j then (α + (Finsupp.single i 1 : ι →₀ ℕ)) j else 0) =
      (∑ j : ι, if P j then α j else 0) + (if P i then 1 else 0) := by
  rw [fiberDeg_add, fiberDeg_single]

/-- Degree `0` in `P`-variables implies degree at most `1` in `P`-variables. -/
theorem HasFiberDegZero.le_one {P : ι → Bool} {σ : MvPowerSeries ι ℝ}
    (h : HasFiberDegZero P σ) : HasFiberDegLeOne P σ := fun α hα ↦ h α (by omega)

/-- Constant power series have degree `0` in any variable subset `P`. -/
theorem HasFiberDegZero.C (P : ι → Bool) (c : ℝ) : HasFiberDegZero P (MvPowerSeries.C c) :=
  fun _ hα ↦ MvPowerSeries.coeff_C_of_ne_zero (by rintro rfl; simp at hα) c

/-- A coordinate variable `X i` with `P i = false` has degree `0` in `P`. -/
theorem HasFiberDegZero.X_of_false {P : ι → Bool} {i : ι} (hi : P i = false) :
    HasFiberDegZero P (MvPowerSeries.X i) := by
  classical
  intro α hα; rw [MvPowerSeries.coeff_X]
  split_ifs with h
  · subst h; simp [fiberDeg_single, hi] at hα
  · rfl

/-- Every coordinate variable `X i` has degree at most `1` in any variable subset `P`. -/
theorem HasFiberDegLeOne.X (P : ι → Bool) (i : ι) : HasFiberDegLeOne P (MvPowerSeries.X i) := by
  classical
  intro α hα; rw [MvPowerSeries.coeff_X]
  split_ifs with h
  · subst h; rw [fiberDeg_single] at hα; split_ifs at hα <;> omega
  · rfl

/-- Degree `0` in `P`-variables is closed under scalar multiplication. -/
theorem HasFiberDegZero.smul {P : ι → Bool} {σ : MvPowerSeries ι ℝ} (c : ℝ)
    (hσ : HasFiberDegZero P σ) : HasFiberDegZero P (c • σ) :=
  fun α hα ↦ by rw [MvPowerSeries.coeff_smul, hσ α hα, mul_zero]

/-- Degree `0` in `P`-variables is closed under finite sums. -/
theorem HasFiberDegZero.sum {κ : Type*} {P : ι → Bool} {s : Finset κ}
    {f : κ → MvPowerSeries ι ℝ} (hf : ∀ k ∈ s, HasFiberDegZero P (f k)) :
    HasFiberDegZero P (∑ k ∈ s, f k) :=
  fun α hα ↦ by rw [map_sum]; exact Finset.sum_eq_zero fun k hk ↦ hf k hk α hα

private lemma hasFiberDeg_mul_aux {k₂ : ℕ} {P : ι → Bool} {σ τ : MvPowerSeries ι ℝ}
    (hσ : HasFiberDegZero P σ)
    (hτ : ∀ α : ι →₀ ℕ, k₂ ≤ (∑ i : ι, if P i then α i else 0) → MvPowerSeries.coeff α τ = 0) :
    ∀ α : ι →₀ ℕ, k₂ ≤ (∑ i : ι, if P i then α i else 0) →
      MvPowerSeries.coeff α (σ * τ) = 0 := by
  classical
  intro α hα; rw [MvPowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [Finset.mem_antidiagonal] at hp
  have hsum : k₂ ≤ (∑ i : ι, if P i then p.1 i else 0) +
      (∑ i : ι, if P i then p.2 i else 0) := by rw [← fiberDeg_add, hp]; exact hα
  by_cases h1 : 1 ≤ ∑ i : ι, if P i then p.1 i else 0
  · rw [hσ p.1 h1, zero_mul]
  · rw [hτ p.2 (by omega), mul_zero]

/-- Degree `0` in `P`-variables is closed under multiplication. -/
theorem HasFiberDegZero.mul {P : ι → Bool} {σ τ : MvPowerSeries ι ℝ}
    (hσ : HasFiberDegZero P σ) (hτ : HasFiberDegZero P τ) : HasFiberDegZero P (σ * τ) :=
  hasFiberDeg_mul_aux hσ hτ

/-- Multiplying a `P`-degree `0` series by a `P`-degree `≤ 1` series has `P`-degree `≤ 1`. -/
theorem HasFiberDegZero.mul_le_one {P : ι → Bool} {σ τ : MvPowerSeries ι ℝ}
    (hσ : HasFiberDegZero P σ) (hτ : HasFiberDegLeOne P τ) : HasFiberDegLeOne P (σ * τ) :=
  hasFiberDeg_mul_aux hσ hτ

/-- Degree at most `1` in `P`-variables is closed under addition. -/
theorem HasFiberDegLeOne.add {P : ι → Bool} {σ τ : MvPowerSeries ι ℝ}
    (hσ : HasFiberDegLeOne P σ) (hτ : HasFiberDegLeOne P τ) : HasFiberDegLeOne P (σ + τ) :=
  fun α hα ↦ by rw [map_add, hσ α hα, hτ α hα, add_zero]

/-- Degree at most `1` in `P`-variables is closed under negation. -/
theorem HasFiberDegLeOne.neg {P : ι → Bool} {σ : MvPowerSeries ι ℝ}
    (hσ : HasFiberDegLeOne P σ) : HasFiberDegLeOne P (-σ) :=
  fun α hα ↦ by rw [map_neg, hσ α hα, neg_zero]

/-- Degree at most `1` in `P`-variables is closed under finite sums. -/
theorem HasFiberDegLeOne.sum {κ : Type*} {P : ι → Bool} {s : Finset κ}
    {f : κ → MvPowerSeries ι ℝ} (hf : ∀ k ∈ s, HasFiberDegLeOne P (f k)) :
    HasFiberDegLeOne P (∑ k ∈ s, f k) :=
  fun α hα ↦ by rw [map_sum]; exact Finset.sum_eq_zero fun k hk ↦ hf k hk α hα

/-- Inversion preserves degree `0` in `P`-variables. -/
theorem HasFiberDegZero.inv {P : ι → Bool} {σ : MvPowerSeries ι ℝ}
    (hσ : HasFiberDegZero P σ) : HasFiberDegZero P σ⁻¹ := by
  classical
  intro α; induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro hα; rw [MvPowerSeries.coeff_inv]
    have hα0 : α ≠ 0 := by rintro rfl; simp at hα
    rw [ite_eq_right (fun h ↦ (hα0 h).elim)]
    suffices hsum : (∑ x ∈ Finset.antidiagonal α,
        if x.2 < α then MvPowerSeries.coeff x.1 σ * MvPowerSeries.coeff x.2 σ⁻¹ else 0) = 0 by
      rw [hsum, mul_zero]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    split_ifs with hlt
    · rw [Finset.mem_antidiagonal] at hx
      have hdeg : 1 ≤ (∑ i : ι, if P i then x.1 i else 0) +
          (∑ i : ι, if P i then x.2 i else 0) := by rw [← fiberDeg_add, hx]; exact hα
      by_cases h1 : 1 ≤ ∑ i : ι, if P i then x.1 i else 0
      · rw [hσ x.1 h1, zero_mul]
      · rw [ih x.2 hlt (by omega), mul_zero]
    · rfl

private lemma hasFiberDegZero_pderiv_nonP {P : ι → Bool} {σ : MvPowerSeries ι ℝ} {i : ι}
    (hσ : HasFiberDegZero P σ) (hi : P i = false) :
    HasFiberDegZero P (MvPowerSeries.pderiv (R := ℝ) i σ) := fun α hα ↦ by
  rw [MvPowerSeries.coeff_pderiv, hσ _ (by rw [fiberDeg_add_single, hi]; simpa using hα), zero_mul]

/-- Differentiating by a non-`P` variable preserves degree at most `1` in `P`. -/
theorem HasFiberDegLeOne.pderiv_nonP {P : ι → Bool} {σ : MvPowerSeries ι ℝ} {i : ι}
    (hσ : HasFiberDegLeOne P σ) (hi : P i = false) :
    HasFiberDegLeOne P (MvPowerSeries.pderiv (R := ℝ) i σ) := fun α hα ↦ by
  rw [MvPowerSeries.coeff_pderiv, hσ _ (by rw [fiberDeg_add_single, hi]; simpa using hα), zero_mul]

/-- Differentiating a `P`-degree `≤ 1` series by a `P`-variable drops the `P`-degree to `0`. -/
theorem HasFiberDegLeOne.pderiv_P {P : ι → Bool} {σ : MvPowerSeries ι ℝ} {i : ι}
    (hσ : HasFiberDegLeOne P σ) (hi : P i = true) :
    HasFiberDegZero P (MvPowerSeries.pderiv (R := ℝ) i σ) := fun α hα ↦ by
  rw [MvPowerSeries.coeff_pderiv, hσ _ (by rw [fiberDeg_add_single, hi]; simp; omega), zero_mul]

/-- Differentiating a `P`-degree `0` series by a `P`-variable annihilates it. -/
theorem HasFiberDegZero.pderiv_P {P : ι → Bool} {σ : MvPowerSeries ι ℝ} {i : ι}
    (hσ : HasFiberDegZero P σ) (hi : P i = true) :
    MvPowerSeries.pderiv (R := ℝ) i σ = 0 := by
  ext α
  rw [MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_zero,
    hσ _ (by rw [fiberDeg_add_single, hi]; simp), zero_mul]

private lemma iterPDeriv_fiberDeg_dichotomy {P : ι → Bool} {σ : MvPowerSeries ι ℝ}
    (hσ : HasFiberDegLeOne P σ) (l : List ι) :
    ((l.filter P).length = 0 → HasFiberDegLeOne P (iterPDeriv l σ)) ∧
    ((l.filter P).length = 1 → HasFiberDegZero P (iterPDeriv l σ)) ∧
    (2 ≤ (l.filter P).length → iterPDeriv l σ = 0) := by
  induction l with
  | nil => exact ⟨fun _ ↦ hσ, fun h ↦ by simp at h, fun h ↦ by simp at h⟩
  | cons i l ih =>
    rcases ih with ⟨ih0, ih1, ih2⟩
    cases hi : P i
    · have hlen : (List.filter P (i :: l)).length = (l.filter P).length := by simp [hi]
      exact ⟨fun h ↦ (ih0 (hlen ▸ h)).pderiv_nonP hi,
        fun h ↦ hasFiberDegZero_pderiv_nonP (ih1 (hlen ▸ h)) hi,
        fun h ↦ by rw [iterPDeriv_cons, ih2 (hlen ▸ h), map_zero]⟩
    · have hlen : (List.filter P (i :: l)).length = (l.filter P).length + 1 := by simp [hi]
      refine ⟨fun _ ↦ by omega, fun _ ↦ (ih0 (by omega)).pderiv_P hi, fun _ ↦ ?_⟩
      rw [iterPDeriv_cons]
      by_cases h1 : (l.filter P).length = 1
      · exact (ih1 h1).pderiv_P hi
      · rw [ih2 (by omega), map_zero]

/-- Any iterated formal partial derivative with at least two `P`-marked indices annihilates
a formal power series of `P`-degree at most `1`. -/
theorem iterPDeriv_eq_zero_of_hasFiberDegLeOne {P : ι → Bool} {σ : MvPowerSeries ι ℝ}
    (hσ : HasFiberDegLeOne P σ) {l : List ι} (hl : 2 ≤ (l.filter P).length) :
    iterPDeriv l σ = 0 := (iterPDeriv_fiberDeg_dichotomy hσ l).2.2 hl
end FiberDeg

/-! ### Formal exponential maps, fiber Jacobians, and Grothendieck connection -/

section FormalExpMaps

/-- Formal exponential map on `ι → ℝ` with smooth coefficients, `φ_x(0) = x`, and
`dφ_x(0) = id`. -/
@[ext]
structure FormalExpMap (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- Formal power series expansion of the exponential map in the fiber coordinates. -/
  series : (ι → ℝ) → ι → MvPowerSeries ι ℝ
  /-- Smooth dependence of each Taylor coefficient on the base point `x`. -/
  smooth_coeff : ∀ i α, ContDiff ℝ ⊤ (fun x ↦ MvPowerSeries.coeff α (series x i))
  /-- Basepoint condition `φ_x(0) = x`. -/
  constantCoeff_eq : ∀ x i, MvPowerSeries.constantCoeff (series x i) = x i
  /-- First-order identity condition `dφ_x(0) = id`. -/
  linear_eq : ∀ x i j,
    MvPowerSeries.coeff (Finsupp.single j 1) (series x i) = if i = j then 1 else 0

/-- The flat standard formal exponential map `φ_x^i(y) = x^i + y^i`. -/
def stdFormalExpMap (ι : Type*) [Fintype ι] [DecidableEq ι] : FormalExpMap ι where
  series x i := MvPowerSeries.C (x i) + MvPowerSeries.X i
  smooth_coeff i α := by
    simp only [map_add, MvPowerSeries.coeff_C, MvPowerSeries.coeff_X]
    refine ContDiff.add ?_ contDiff_const
    split_ifs <;> [exact contDiff_apply ℝ (fun _ : ι ↦ ℝ) i; exact contDiff_const]
  constantCoeff_eq x i := by simp
  linear_eq x i j := by
    simp only [map_add, MvPowerSeries.coeff_C, MvPowerSeries.coeff_X]
    have h0 : Finsupp.single j 1 ≠ (0 : ι →₀ ℕ) := by intro h; simpa using DFunLike.congr_fun h j
    have heq : (Finsupp.single j 1 = Finsupp.single i 1) ↔ i = j := by
      rw [Finsupp.single_left_inj one_ne_zero, eq_comm]
    simp [h0, heq]

@[simp] theorem stdFormalExpMap_series {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (i : ι) :
    (stdFormalExpMap ι).series x i = MvPowerSeries.C (x i) + MvPowerSeries.X i := rfl

/-- A quadratic formal exponential map `φ_x^i(y) = x^i + y^i + ∑_{j,k} c^i_{jk}(x) y^j y^k`. -/
def quadraticFormalExpMap (ι : Type*) [Fintype ι] [DecidableEq ι]
    (c : (ι → ℝ) → ι → ι → ι → ℝ)
    (hc_smooth : ∀ i j k, ContDiff ℝ ⊤ (fun x ↦ c x i j k)) : FormalExpMap ι where
  series x i := (stdFormalExpMap ι).series x i +
    ∑ j : ι, ∑ k : ι, MvPowerSeries.C (c x i j k) * MvPowerSeries.X j * MvPowerSeries.X k
  smooth_coeff i α := by
    have hfn : (fun x ↦ MvPowerSeries.coeff α ((stdFormalExpMap ι).series x i +
        ∑ j : ι, ∑ k : ι, MvPowerSeries.C (c x i j k) * MvPowerSeries.X j * MvPowerSeries.X k)) =
        fun x ↦ MvPowerSeries.coeff α ((stdFormalExpMap ι).series x i) +
          ∑ j : ι, ∑ k : ι, c x i j k *
            MvPowerSeries.coeff α (MvPowerSeries.X j * MvPowerSeries.X k) := by
      ext x; simp [map_add, map_sum, mul_assoc, MvPowerSeries.coeff_C_mul]
    rw [hfn]
    exact ((stdFormalExpMap ι).smooth_coeff i α).add
      (ContDiff.sum fun j _ ↦ ContDiff.sum fun k _ ↦ (hc_smooth i j k).mul contDiff_const)
  constantCoeff_eq x i := by simp [map_sum]
  linear_eq x i m := by
    rw [map_add, (stdFormalExpMap ι).linear_eq x i m, map_sum]
    have hquad : (∑ j : ι, MvPowerSeries.coeff (Finsupp.single m 1)
        (∑ k : ι, MvPowerSeries.C (c x i j k) * MvPowerSeries.X j * MvPowerSeries.X k)) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_; rw [map_sum]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp only [mul_assoc, MvPowerSeries.coeff_C_mul, MvPowerSeries.X_def,
        MvPowerSeries.monomial_mul_monomial]
      have hne : Finsupp.single m 1 ≠ Finsupp.single j 1 + Finsupp.single k 1 := by
        intro h; have hsum := congrArg (fun α : ι →₀ ℕ ↦ α.sum fun _ n ↦ n) h
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl,
          Finsupp.sum_single_index rfl] at hsum; omega
      rw [MvPowerSeries.coeff_monomial_ne hne, mul_zero]
    rw [hquad, add_zero]

@[simp] theorem quadraticFormalExpMap_series {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : (ι → ℝ) → ι → ι → ι → ℝ) (hc_smooth : ∀ i j k, ContDiff ℝ ⊤ (fun x ↦ c x i j k))
    (x : ι → ℝ) (i : ι) :
    (quadraticFormalExpMap ι c hc_smooth).series x i = MvPowerSeries.C (x i) + MvPowerSeries.X i +
      ∑ j : ι, ∑ k : ι, MvPowerSeries.C (c x i j k) * MvPowerSeries.X j * MvPowerSeries.X k := rfl
end FormalExpMaps

section BaseDeriv

/-- Coefficientwise base partial derivative `∂ / ∂ x^l` of a formal section `σ`. -/
def baseDeriv {ι : Type*} [DecidableEq ι] (l : ι) (σ : (ι → ℝ) → MvPowerSeries ι ℝ)
    (x : ι → ℝ) : MvPowerSeries ι ℝ :=
  fun α ↦ fderiv ℝ (fun x' ↦ MvPowerSeries.coeff α (σ x')) x (Pi.single l 1)

@[simp] theorem coeff_baseDeriv {ι : Type*} [DecidableEq ι] (l : ι)
    (σ : (ι → ℝ) → MvPowerSeries ι ℝ) (x : ι → ℝ) (α : ι →₀ ℕ) :
    MvPowerSeries.coeff α (baseDeriv l σ x) =
      fderiv ℝ (fun x' ↦ MvPowerSeries.coeff α (σ x')) x (Pi.single l 1) := rfl

private lemma baseDeriv_add {ι : Type*} [Finite ι] [DecidableEq ι] (l : ι)
    {σ τ : (ι → ℝ) → MvPowerSeries ι ℝ} {x : ι → ℝ}
    (hσ : ∀ α, DifferentiableAt ℝ (fun x' ↦ MvPowerSeries.coeff α (σ x')) x)
    (hτ : ∀ α, DifferentiableAt ℝ (fun x' ↦ MvPowerSeries.coeff α (τ x')) x) :
    baseDeriv l (σ + τ) x = baseDeriv l σ x + baseDeriv l τ x := by
  let _ : Fintype ι := Fintype.ofFinite ι
  ext α; simp only [coeff_baseDeriv, Pi.add_apply, map_add]
  have hsum : (fun x' ↦ MvPowerSeries.coeff α (σ x') + MvPowerSeries.coeff α (τ x')) =
      (fun x' ↦ MvPowerSeries.coeff α (σ x')) + (fun x' ↦ MvPowerSeries.coeff α (τ x')) := rfl
  rw [hsum, fderiv_add (hσ α) (hτ α), add_apply]

private lemma baseDeriv_mul {ι : Type*} [Finite ι] [DecidableEq ι] (l : ι)
    {σ τ : (ι → ℝ) → MvPowerSeries ι ℝ} {x : ι → ℝ}
    (hσ : ∀ α, DifferentiableAt ℝ (fun x' ↦ MvPowerSeries.coeff α (σ x')) x)
    (hτ : ∀ α, DifferentiableAt ℝ (fun x' ↦ MvPowerSeries.coeff α (τ x')) x) :
    baseDeriv l (σ * τ) x = σ x * baseDeriv l τ x + baseDeriv l σ x * τ x := by
  let _ : Fintype ι := Fintype.ofFinite ι
  ext α; simp only [coeff_baseDeriv, Pi.mul_apply, map_add, MvPowerSeries.coeff_mul]
  have hfun : (fun x' ↦ ∑ p ∈ Finset.antidiagonal α,
      MvPowerSeries.coeff p.1 (σ x') * MvPowerSeries.coeff p.2 (τ x')) =
      ∑ p ∈ Finset.antidiagonal α,
        fun x' ↦ MvPowerSeries.coeff p.1 (σ x') * MvPowerSeries.coeff p.2 (τ x') := by ext x'; simp
  rw [hfun, fderiv_sum fun p _ ↦ (hσ p.1).mul (hτ p.2), sum_apply]
  have hterm : (∑ p ∈ Finset.antidiagonal α,
      fderiv ℝ (fun x' ↦ MvPowerSeries.coeff p.1 (σ x') * MvPowerSeries.coeff p.2 (τ x'))
        x (Pi.single l 1)) = ∑ p ∈ Finset.antidiagonal α,
      (MvPowerSeries.coeff p.1 (σ x) *
          fderiv ℝ (fun x' ↦ MvPowerSeries.coeff p.2 (τ x')) x (Pi.single l 1) +
        fderiv ℝ (fun x' ↦ MvPowerSeries.coeff p.1 (σ x')) x (Pi.single l 1) *
          MvPowerSeries.coeff p.2 (τ x)) := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hmul : (fun x' ↦ MvPowerSeries.coeff p.1 (σ x') * MvPowerSeries.coeff p.2 (τ x')) =
        (fun x' ↦ MvPowerSeries.coeff p.1 (σ x')) * (fun x' ↦ MvPowerSeries.coeff p.2 (τ x')) := rfl
    rw [hmul, fderiv_mul (hσ p.1) (hτ p.2)]; simp [smul_eq_mul, mul_comm]
  rw [hterm, Finset.sum_add_distrib]
end BaseDeriv

section GrothendieckConn
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The formal fiber Jacobian matrix `(∂ φ^k / ∂ y^j)` at base point `x`. -/
def fiberJacobian (φ : FormalExpMap ι) (x : ι → ℝ) : Matrix ι ι (MvPowerSeries ι ℝ) :=
  Matrix.of fun k j ↦ MvPowerSeries.pderiv (R := ℝ) j (φ.series x k)

@[simp] theorem fiberJacobian_apply (φ : FormalExpMap ι) (x : ι → ℝ) (k j : ι) :
    fiberJacobian φ x k j = MvPowerSeries.pderiv (R := ℝ) j (φ.series x k) := rfl

/-- Evaluating the fiber Jacobian at `y = 0` gives the identity matrix. -/
theorem constantCoeff_fiberJacobian (φ : FormalExpMap ι) (x : ι → ℝ) :
    (fiberJacobian φ x).map MvPowerSeries.constantCoeff = 1 := by
  ext k j
  simp only [Matrix.map_apply, fiberJacobian_apply, Matrix.one_apply]
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_pderiv]
  simpa using φ.linear_eq x k j

private lemma isUnit_det_of_map_constantCoeff_eq_one {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix κ κ (MvPowerSeries ι ℝ)) (hM : M.map MvPowerSeries.constantCoeff = 1) :
    IsUnit M.det := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, RingHom.map_det, RingHom.mapMatrix_apply, hM,
    Matrix.det_one]
  exact isUnit_one

/-- The determinant of the fiber Jacobian is a unit in `MvPowerSeries ι ℝ`. -/
theorem isUnit_det_fiberJacobian (φ : FormalExpMap ι) (x : ι → ℝ) :
    IsUnit (fiberJacobian φ x).det :=
  isUnit_det_of_map_constantCoeff_eq_one (fiberJacobian φ x) (constantCoeff_fiberJacobian φ x)

/-- The inverse of the formal fiber Jacobian matrix `(∂ φ / ∂ y)⁻¹`. -/
def fiberJacobianInv (φ : FormalExpMap ι) (x : ι → ℝ) : Matrix ι ι (MvPowerSeries ι ℝ) :=
  (fiberJacobian φ x)⁻¹

/-- Left inverse identity `(∂ φ / ∂ y)⁻¹ * (∂ φ / ∂ y) = 1`. -/
theorem fiberJacobianInv_mul (φ : FormalExpMap ι) (x : ι → ℝ) :
    fiberJacobianInv φ x * fiberJacobian φ x = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_det_fiberJacobian φ x)

/-- Right inverse identity `(∂ φ / ∂ y) * (∂ φ / ∂ y)⁻¹ = 1`. -/
theorem mul_fiberJacobianInv (φ : FormalExpMap ι) (x : ι → ℝ) :
    fiberJacobian φ x * fiberJacobianInv φ x = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_det_fiberJacobian φ x)

/-- Evaluating the inverse fiber Jacobian at `y = 0` gives the identity matrix. -/
theorem constantCoeff_fiberJacobianInv (φ : FormalExpMap ι) (x : ι → ℝ) :
    (fiberJacobianInv φ x).map MvPowerSeries.constantCoeff = 1 := by
  have hmul : ((fiberJacobian φ x).map MvPowerSeries.constantCoeff) *
      ((fiberJacobianInv φ x).map MvPowerSeries.constantCoeff) = 1 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul, mul_fiberJacobianInv,
      map_one]
  simpa [constantCoeff_fiberJacobian] using hmul

private lemma constantCoeff_fiberJacobianInv_entry (φ : FormalExpMap ι) (x : ι → ℝ) (i j : ι) :
    MvPowerSeries.constantCoeff (fiberJacobianInv φ x i j) = if i = j then 1 else 0 := by
  simpa [Matrix.one_apply] using congrArg (fun M : Matrix ι ι ℝ ↦ M i j)
    (constantCoeff_fiberJacobianInv φ x)

/-- The formal Grothendieck connection coefficients
`R^j_l(x, y) = - ∑ k, ((∂φ/∂y)⁻¹)^j_k * (∂φ^k/∂x^l)`. -/
def grothendieckR (φ : FormalExpMap ι) (x : ι → ℝ) (l j : ι) : MvPowerSeries ι ℝ :=
  - ∑ k : ι, fiberJacobianInv φ x j k * baseDeriv l (fun x' ↦ φ.series x' k) x

private lemma constantCoeff_baseDeriv_series (φ : FormalExpMap ι) (x : ι → ℝ) (l k : ι) :
    MvPowerSeries.constantCoeff (baseDeriv l (fun x' ↦ φ.series x' k) x) =
      if k = l then 1 else 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_baseDeriv]
  have hfun : (fun x' ↦ MvPowerSeries.coeff (0 : ι →₀ ℕ) (φ.series x' k)) =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) k) :=
    funext fun x' ↦ φ.constantCoeff_eq x' k
  rw [hfun, ContinuousLinearMap.fderiv, ContinuousLinearMap.proj_apply, Pi.single_apply, eq_comm]

/-- Evaluating `grothendieckR` at the zero section `y = 0` yields `- δ^j_l`. -/
theorem constantCoeff_grothendieckR (φ : FormalExpMap ι) (x : ι → ℝ) (l j : ι) :
    MvPowerSeries.constantCoeff (grothendieckR φ x l j) = if j = l then -1 else 0 := by
  rw [grothendieckR, map_neg, map_sum]
  have hdiag : ∀ k : ι, MvPowerSeries.constantCoeff
      (fiberJacobianInv φ x j k * baseDeriv l (fun x' ↦ φ.series x' k) x) =
      if j = k then (if k = l then 1 else 0) else 0 := fun k ↦ by
    rw [map_mul, constantCoeff_baseDeriv_series, constantCoeff_fiberJacobianInv_entry]
    split_ifs <;> ring
  simp only [hdiag]
  rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [Ne.symm hkj]) (fun hj ↦ by simp at hj)]
  split_ifs <;> simp_all

/-- The `l`-th coordinate component of the classical Grothendieck connection `D_G`. -/
def grothendieckConn (φ : FormalExpMap ι) (σ : (ι → ℝ) → MvPowerSeries ι ℝ)
    (x : ι → ℝ) (l : ι) : MvPowerSeries ι ℝ :=
  baseDeriv l σ x + ∑ j : ι, grothendieckR φ x l j * MvPowerSeries.pderiv (R := ℝ) j (σ x)

/-- Directional classical Grothendieck connection `D_G^ξ σ = ∑ l, ξ^l • (D_G)_l σ`. -/
def grothendieckConnDir (φ : FormalExpMap ι) (ξ : (ι → ℝ) → ι → ℝ)
    (σ : (ι → ℝ) → MvPowerSeries ι ℝ) (x : ι → ℝ) : MvPowerSeries ι ℝ :=
  ∑ l : ι, ξ x l • grothendieckConn φ σ x l

/-- The coordinate sections `x ↦ φ.series x k` are `D_G`-flat. -/
theorem grothendieckConn_series (φ : FormalExpMap ι) (k : ι) (x : ι → ℝ) (l : ι) :
    grothendieckConn φ (fun x' ↦ φ.series x' k) x l = 0 := by
  rw [grothendieckConn]
  have hsum : (∑ j : ι, grothendieckR φ x l j *
      MvPowerSeries.pderiv (R := ℝ) j (φ.series x k)) =
      - baseDeriv l (fun x' ↦ φ.series x' k) x := by
    simp only [grothendieckR, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hterm : ∀ m : ι, (∑ j : ι, fiberJacobianInv φ x j m *
        baseDeriv l (fun x' ↦ φ.series x' m) x *
        MvPowerSeries.pderiv (R := ℝ) j (φ.series x k)) =
        (if k = m then 1 else 0) * baseDeriv l (fun x' ↦ φ.series x' m) x := fun m ↦ by
      have hmul : (∑ j : ι, MvPowerSeries.pderiv (R := ℝ) j (φ.series x k) *
          fiberJacobianInv φ x j m) = if k = m then 1 else 0 := by
        simpa [Matrix.mul_apply, Matrix.one_apply, fiberJacobian_apply] using congrArg
          (fun M : Matrix ι ι (MvPowerSeries ι ℝ) ↦ M k m) (mul_fiberJacobianInv φ x)
      rw [← hmul, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp only [hterm]
    rw [Finset.sum_eq_single k (fun m _ hmk ↦ by simp [Ne.symm hmk]) (fun hk ↦ by simp at hk)]
    simp
  rw [hsum, add_neg_cancel]

/-- Additivity of the classical Grothendieck connection on differentiable sections. -/
theorem grothendieckConn_add (φ : FormalExpMap ι) {σ τ : (ι → ℝ) → MvPowerSeries ι ℝ}
    {x : ι → ℝ} {l : ι}
    (hσ : ∀ α, DifferentiableAt ℝ (fun x' ↦ MvPowerSeries.coeff α (σ x')) x)
    (hτ : ∀ α, DifferentiableAt ℝ (fun x' ↦ MvPowerSeries.coeff α (τ x')) x) :
    grothendieckConn φ (σ + τ) x l = grothendieckConn φ σ x l + grothendieckConn φ τ x l := by
  rw [grothendieckConn, baseDeriv_add l hσ hτ]
  simp only [grothendieckConn, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
  abel

/-- Leibniz rule for the classical Grothendieck connection on differentiable sections. -/
theorem grothendieckConn_mul (φ : FormalExpMap ι) {σ τ : (ι → ℝ) → MvPowerSeries ι ℝ}
    {x : ι → ℝ} {l : ι}
    (hσ : ∀ α, DifferentiableAt ℝ (fun x' ↦ MvPowerSeries.coeff α (σ x')) x)
    (hτ : ∀ α, DifferentiableAt ℝ (fun x' ↦ MvPowerSeries.coeff α (τ x')) x) :
    grothendieckConn φ (σ * τ) x l =
      σ x * grothendieckConn φ τ x l + grothendieckConn φ σ x l * τ x := by
  rw [grothendieckConn, baseDeriv_mul l hσ hτ]
  simp only [grothendieckConn, Pi.mul_apply, Derivation.leibniz, smul_eq_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  have h1 : (∑ j : ι, grothendieckR φ x l j * (σ x * MvPowerSeries.pderiv (R := ℝ) j (τ x))) =
      ∑ j : ι, σ x * (grothendieckR φ x l j * MvPowerSeries.pderiv (R := ℝ) j (τ x)) :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : (∑ j : ι, grothendieckR φ x l j * (τ x * MvPowerSeries.pderiv (R := ℝ) j (σ x))) =
      ∑ j : ι, τ x * (grothendieckR φ x l j * MvPowerSeries.pderiv (R := ℝ) j (σ x)) :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, h2, mul_comm (baseDeriv l σ x + _) (τ x), mul_add, mul_comm (τ x) (baseDeriv l σ x)]
  simp_rw [← Finset.mul_sum]
  abel

/-- Constant sections are flat for the classical Grothendieck connection. -/
theorem grothendieckConn_C (φ : FormalExpMap ι) (c : ℝ) (x : ι → ℝ) (l : ι) :
    grothendieckConn φ (fun _ ↦ MvPowerSeries.C c) x l = 0 := by
  have hbase : baseDeriv l (fun _ ↦ (MvPowerSeries.C c : MvPowerSeries ι ℝ)) x = 0 := by
    ext α; simp
  simp [grothendieckConn, hbase]

/-- Formal Taylor pullback `T φ^* p` of a polynomial `p : MvPolynomial ι ℝ`. -/
def polyPullback (φ : FormalExpMap ι) (p : MvPolynomial ι ℝ) (x : ι → ℝ) : MvPowerSeries ι ℝ :=
  MvPolynomial.aeval (φ.series x) p

@[simp] theorem polyPullback_C (φ : FormalExpMap ι) (c : ℝ) (x : ι → ℝ) :
    polyPullback φ (MvPolynomial.C c) x = MvPowerSeries.C c := by
  simp [polyPullback, MvPowerSeries.algebraMap_apply]

@[simp] theorem polyPullback_X (φ : FormalExpMap ι) (i : ι) (x : ι → ℝ) :
    polyPullback φ (MvPolynomial.X i) x = φ.series x i := by simp [polyPullback]

private lemma contDiff_coeff_polyPullback (φ : FormalExpMap ι) (p : MvPolynomial ι ℝ) :
    ∀ α, ContDiff ℝ ⊤ (fun x ↦ MvPowerSeries.coeff α (polyPullback φ p x)) := by
  induction p using MvPolynomial.induction_on with
  | C c => intro α; simp only [polyPullback_C]; exact contDiff_const
  | add p q hp hq => intro α; simpa [polyPullback, map_add] using (hp α).add (hq α)
  | mul_X p i hp =>
    intro α; simp only [polyPullback, map_mul, MvPolynomial.aeval_X, MvPowerSeries.coeff_mul]
    exact ContDiff.sum fun q _ ↦ (hp q.1).mul (φ.smooth_coeff i q.2)

/-- The formal Taylor pullback of any multivariate polynomial is `D_G`-flat. -/
theorem grothendieckConn_polyPullback (φ : FormalExpMap ι) (p : MvPolynomial ι ℝ)
    (x : ι → ℝ) (l : ι) : grothendieckConn φ (polyPullback φ p) x l = 0 := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [show polyPullback φ (MvPolynomial.C c) = fun _ ↦ MvPowerSeries.C c from
      funext fun _ ↦ polyPullback_C φ c _, grothendieckConn_C]
  | add p q hp hq =>
    rw [show polyPullback φ (p + q) = polyPullback φ p + polyPullback φ q from
        funext fun x' ↦ by simp [polyPullback, map_add],
      grothendieckConn_add φ
        (fun α ↦ (contDiff_coeff_polyPullback φ p α).differentiable (by simp) x)
        (fun α ↦ (contDiff_coeff_polyPullback φ q α).differentiable (by simp) x), hp, hq, add_zero]
  | mul_X p i hp =>
    rw [show polyPullback φ (p * MvPolynomial.X i) = polyPullback φ p * (fun x' ↦ φ.series x' i)
        from funext fun x' ↦ by simp [polyPullback, map_mul],
      grothendieckConn_mul φ
        (fun α ↦ (contDiff_coeff_polyPullback φ p α).differentiable (by simp) x)
        (fun α ↦ (φ.smooth_coeff i α).differentiable (by simp) x),
      grothendieckConn_series, hp, mul_zero, zero_mul, add_zero]

/-- Evaluating the formal Taylor pullback `T φ^* p` at `y = 0` recovers `MvPolynomial.eval x p`. -/
theorem constantCoeff_polyPullback (φ : FormalExpMap ι) (p : MvPolynomial ι ℝ) (x : ι → ℝ) :
    MvPowerSeries.constantCoeff (polyPullback φ p x) = MvPolynomial.eval x p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [polyPullback, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [polyPullback, map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X] at hp ⊢
    rw [hp, φ.constantCoeff_eq]

/-- Uniqueness of `D_G`-flat sections: any differentiable `D_G`-flat section vanishing on `y = 0`
vanishes identically. -/
theorem eq_zero_of_grothendieckConn_eq_zero (φ : FormalExpMap ι)
    {σ : (ι → ℝ) → MvPowerSeries ι ℝ} (hconn : ∀ x l, grothendieckConn φ σ x l = 0)
    (hconst : ∀ x, MvPowerSeries.constantCoeff (σ x) = 0)
    (hdiff : ∀ α, Differentiable ℝ (fun x ↦ MvPowerSeries.coeff α (σ x))) : ∀ x, σ x = 0 := by
  have hdeg : ∀ N : ℕ, ∀ α : ι →₀ ℕ, α.sum (fun _ n ↦ n) = N → ∀ x,
      MvPowerSeries.coeff α (σ x) = 0 := by
    intro N; induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro α hα x; cases N with
      | zero =>
        have hα0 : α = 0 := by
          ext i; by_contra hi
          have hpos : 0 < α.sum (fun _ n ↦ n) := Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
            ⟨i, Finsupp.mem_support_iff.mpr hi, Nat.pos_of_ne_zero hi⟩
          omega
        subst hα0; exact hconst x
      | succ M =>
        have hne : α ≠ 0 := by rintro rfl; simp at hα
        obtain ⟨l, hl⟩ := Finsupp.ne_iff.mp hne
        let β : ι →₀ ℕ := α - Finsupp.single l 1
        have hβα : β + Finsupp.single l 1 = α := Finsupp.sub_add_single_one_cancel hl
        have hβsum : β.sum (fun _ n ↦ n) = M := by
          have hsum := congrArg (fun γ : ι →₀ ℕ ↦ γ.sum fun _ n ↦ n) hβα
          rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
            Finsupp.sum_single_index rfl, hα] at hsum; omega
        have hconn_coeff := congrArg (MvPowerSeries.coeff β) (hconn x l)
        rw [map_zero, grothendieckConn, map_add, coeff_baseDeriv, map_sum] at hconn_coeff
        have hfd0 : HasFDerivAt (fun x' ↦ MvPowerSeries.coeff β (σ x')) 0 x :=
          (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun x' ↦ ih M (Nat.lt_succ_self M) β hβsum x')
        have hbase0 : fderiv ℝ (fun x' ↦ MvPowerSeries.coeff β (σ x')) x (Pi.single l 1) = 0 := by
          rw [(hdiff β x).hasFDerivAt.unique hfd0, zero_apply]
        have hsingle : ∀ j : ι, MvPowerSeries.coeff β
            (grothendieckR φ x l j * MvPowerSeries.pderiv (R := ℝ) j (σ x)) =
            (if j = l then -1 else 0) * (MvPowerSeries.coeff α (σ x) * ((β l : ℝ) + 1)) := by
          intro j; rw [MvPowerSeries.coeff_mul, Finset.sum_eq_single ((0 : ι →₀ ℕ), β)]
          · rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_grothendieckR,
              MvPowerSeries.coeff_pderiv]
            split_ifs with hjl
            · subst hjl; rw [hβα]
            · simp
          · intro p hp hpne; rw [Finset.mem_antidiagonal] at hp
            have hp1 : p.1 ≠ 0 := fun hp10 ↦ hpne (by ext <;> simp_all)
            have hp1_pos : 1 ≤ p.1.sum (fun _ n ↦ n) := by
              obtain ⟨m, hm⟩ := Finsupp.ne_iff.mp hp1
              exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
                ⟨m, Finsupp.mem_support_iff.mpr hm, Nat.pos_of_ne_zero hm⟩
            have hp2_sum : p.2.sum (fun _ n ↦ n) + p.1.sum (fun _ n ↦ n) = M := by
              rw [add_comm, ← Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), hp, hβsum]
            have hlt : (p.2 + Finsupp.single j 1).sum (fun _ n ↦ n) < M + 1 := by
              rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
                Finsupp.sum_single_index rfl]; omega
            rw [MvPowerSeries.coeff_pderiv, ih _ hlt _ rfl x, zero_mul, mul_zero]
          · intro hmem; exact (hmem (Finset.mem_antidiagonal.mpr (zero_add β))).elim
        simp only [hsingle, hbase0, zero_add] at hconn_coeff
        rw [Finset.sum_eq_single l (fun j _ hjl ↦ by simp [hjl])
          (fun hl' ↦ by simp at hl')] at hconn_coeff
        have hmul0 : MvPowerSeries.coeff α (σ x) * ((β l : ℝ) + 1) = 0 := by simpa using hconn_coeff
        exact (mul_eq_zero.mp hmul0).resolve_right (by positivity)
  intro x; ext α; exact hdeg (α.sum fun _ n ↦ n) α rfl x
end GrothendieckConn

/-! ### Canonical Darboux Poisson bivector and cotangent bundle lift -/

section CotangentLift

/-- Canonical Darboux Poisson bivector on `ℝ^(2d)` indexed by `Fin d ⊕ Fin d`. -/
def darbouxPoisson (d : ℕ) : (Fin d ⊕ Fin d) → (Fin d ⊕ Fin d) → ℝ
  | Sum.inl a, Sum.inr b => if a = b then 1 else 0
  | Sum.inr a, Sum.inl b => if a = b then -1 else 0
  | _, _ => 0

/-- Skew-symmetry of the canonical Darboux Poisson bivector. -/
theorem darbouxPoisson_skew (d : ℕ) (i j : Fin d ⊕ Fin d) :
    darbouxPoisson d i j = -darbouxPoisson d j i := by
  cases i <;> cases j <;> simp only [darbouxPoisson, neg_zero] <;> split_ifs <;> simp_all

@[simp] theorem darbouxPoisson_inl_inl (d : ℕ) (a b : Fin d) :
    darbouxPoisson d (Sum.inl a) (Sum.inl b) = 0 := rfl

@[simp] theorem darbouxPoisson_inr_inr (d : ℕ) (a b : Fin d) :
    darbouxPoisson d (Sum.inr a) (Sum.inr b) = 0 := rfl

/-- Characterization of nonvanishing entries of the canonical Darboux Poisson bivector. -/
theorem darbouxPoisson_ne_zero_iff (d : ℕ) (i j : Fin d ⊕ Fin d) :
    darbouxPoisson d i j ≠ 0 ↔
      ∃ a : Fin d, (i = Sum.inl a ∧ j = Sum.inr a) ∨ (i = Sum.inr a ∧ j = Sum.inl a) := by
  cases i <;> cases j <;> simp [darbouxPoisson, eq_comm]

private lemma notMem_range_mapDomain_inl {d : ℕ} {α : Fin d ⊕ Fin d →₀ ℕ} {m : Fin d}
    (hm : α (Sum.inr m) ≠ 0) :
    α ∉ Set.range (Finsupp.mapDomain (Sum.inl : Fin d → Fin d ⊕ Fin d)) := by
  rintro ⟨β, hβ⟩
  have h0 := congrArg (fun γ : Fin d ⊕ Fin d →₀ ℕ ↦ γ (Sum.inr m)) hβ
  rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp)] at h0; exact hm h0.symm

private lemma coeff_single_rename_inl {d : ℕ} (σ : MvPowerSeries (Fin d) ℝ) (m : Fin d) :
    MvPowerSeries.coeff (Finsupp.single (Sum.inl m) 1)
      (MvPowerSeries.rename (Sum.inl : Fin d → Fin d ⊕ Fin d) σ) =
      MvPowerSeries.coeff (Finsupp.single m 1) σ := by
  let e : Fin d ↪ Fin d ⊕ Fin d := ⟨Sum.inl, Sum.inl_injective⟩
  have h : MvPowerSeries.coeff (Finsupp.embDomain e (Finsupp.single m 1))
      (MvPowerSeries.rename e σ) = MvPowerSeries.coeff (Finsupp.single m 1) σ :=
    MvPowerSeries.coeff_embDomain_rename e σ (Finsupp.single m 1)
  rwa [Finsupp.embDomain_single] at h

private lemma contDiff_coeff_mul {κ : Type*} [Fintype κ] {F G : (κ → ℝ) → MvPowerSeries κ ℝ}
    (hF : ∀ α, ContDiff ℝ ⊤ (fun q ↦ MvPowerSeries.coeff α (F q)))
    (hG : ∀ α, ContDiff ℝ ⊤ (fun q ↦ MvPowerSeries.coeff α (G q))) :
    ∀ α, ContDiff ℝ ⊤ (fun q ↦ MvPowerSeries.coeff α (F q * G q)) := by
  classical
  intro α; simp only [MvPowerSeries.coeff_mul]
  exact ContDiff.sum fun p _ ↦ (hF p.1).mul (hG p.2)

private lemma contDiff_coeff_prod {κ τ : Type*} [Fintype κ]
    (s : Finset τ) (F : τ → (κ → ℝ) → MvPowerSeries κ ℝ)
    (hF : ∀ t ∈ s, ∀ α, ContDiff ℝ ⊤ (fun q ↦ MvPowerSeries.coeff α (F t q))) :
    ∀ α, ContDiff ℝ ⊤ (fun q ↦ MvPowerSeries.coeff α (∏ t ∈ s, F t q)) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro α; simp only [Finset.prod_empty]; exact contDiff_const
  | insert a s ha ih =>
    intro α; simp only [Finset.prod_insert ha]
    exact contDiff_coeff_mul (hF a (Finset.mem_insert_self a s))
      (ih fun t ht ↦ hF t (Finset.mem_insert_of_mem ht)) α

private lemma contDiff_coeff_det {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : (κ → ℝ) → Matrix κ κ (MvPowerSeries κ ℝ))
    (hM : ∀ i j α, ContDiff ℝ ⊤ (fun q ↦ MvPowerSeries.coeff α (M q i j))) :
    ∀ α, ContDiff ℝ ⊤ (fun q ↦ MvPowerSeries.coeff α (M q).det) := by
  intro α; simp only [Matrix.det_apply, map_sum]
  refine ContDiff.sum fun π _ ↦ ?_
  have hsmul : (fun q ↦ MvPowerSeries.coeff α (Equiv.Perm.sign π • ∏ i : κ, M q (π i) i)) =
      fun q ↦ ((Equiv.Perm.sign π : ℤ) : ℝ) * MvPowerSeries.coeff α (∏ i : κ, M q (π i) i) := by
    ext q; rw [Units.smul_def, map_zsmul, zsmul_eq_mul]
  rw [hsmul]
  exact contDiff_const.mul (contDiff_coeff_prod Finset.univ (fun i q ↦ M q (π i) i)
    (fun i _ β ↦ hM (π i) i β) α)

private lemma contDiff_coeff_inv_of_constantCoeff_eq_one {κ : Type*} [Fintype κ]
    (D : (κ → ℝ) → MvPowerSeries κ ℝ)
    (hD : ∀ α, ContDiff ℝ ⊤ (fun q ↦ MvPowerSeries.coeff α (D q)))
    (hconst : ∀ q, MvPowerSeries.constantCoeff (D q) = 1) :
    ∀ α, ContDiff ℝ ⊤ (fun q ↦ MvPowerSeries.coeff α (D q)⁻¹) := by
  classical
  intro α; induction α using WellFoundedLT.induction with
  | ind α ih =>
    by_cases hα0 : α = 0
    · subst hα0
      have hfun : (fun q ↦ MvPowerSeries.coeff (0 : κ →₀ ℕ) (D q)⁻¹) = fun _ ↦ 1 := by
        ext q; rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
          MvPowerSeries.constantCoeff_inv, hconst q, inv_one]
      rw [hfun]; exact contDiff_const
    · have hfun : (fun q ↦ MvPowerSeries.coeff α (D q)⁻¹) = fun q ↦ (-1 : ℝ) *
          ∑ p ∈ Finset.antidiagonal α,
            if p.2 < α then MvPowerSeries.coeff p.1 (D q) * MvPowerSeries.coeff p.2 (D q)⁻¹
            else 0 := by
        ext q; rw [MvPowerSeries.coeff_inv, ite_eq_right (fun h ↦ (hα0 h).elim), hconst q, inv_one]
      rw [hfun]; refine contDiff_const.mul (ContDiff.sum fun p _ ↦ ?_)
      split_ifs with hlt
      · exact (hD p.1).mul (ih p.2 hlt)
      · exact contDiff_const

private lemma ringInverse_eq_inv_of_isUnit {κ : Type*} {d : MvPowerSeries κ ℝ} (hd : IsUnit d) :
    Ring.inverse d = d⁻¹ :=
  left_inv_eq_right_inv (Ring.inverse_mul_cancel d hd)
    (MvPowerSeries.mul_inv_cancel d (MvPowerSeries.isUnit_iff_constantCoeff.mp hd).ne_zero)

private lemma contDiff_coeff_fiberJacobianInv {d : ℕ} (φ : FormalExpMap (Fin d)) :
    ∀ i j α, ContDiff ℝ ⊤ (fun q ↦ MvPowerSeries.coeff α (fiberJacobianInv φ q i j)) := by
  have hJ : ∀ i j α, ContDiff ℝ ⊤ (fun q ↦ MvPowerSeries.coeff α (fiberJacobian φ q i j)) :=
    fun i j α ↦ by
      simp only [fiberJacobian_apply, MvPowerSeries.coeff_pderiv]
      exact (φ.smooth_coeff i (α + Finsupp.single j 1)).mul contDiff_const
  have hdet_inv := contDiff_coeff_inv_of_constantCoeff_eq_one _
    (contDiff_coeff_det (fiberJacobian φ) hJ) fun q ↦ by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, constantCoeff_fiberJacobian, Matrix.det_one]
  intro i j α
  have heq : (fun q ↦ MvPowerSeries.coeff α (fiberJacobianInv φ q i j)) = fun q ↦
      MvPowerSeries.coeff α (((fiberJacobian φ q).det)⁻¹ * (fiberJacobian φ q).adjugate i j) := by
    ext q; rw [fiberJacobianInv, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul,
      ringInverse_eq_inv_of_isUnit (isUnit_det_fiberJacobian φ q)]
  rw [heq]; refine contDiff_coeff_mul hdet_inv (fun β ↦ ?_) α
  simp_rw [Matrix.adjugate_apply]
  refine contDiff_coeff_det (fun q ↦ (fiberJacobian φ q).updateRow j (Pi.single i 1))
    (fun r s γ ↦ ?_) β
  by_cases hrs : r = j
  · subst hrs; simp only [Matrix.updateRow_self]; exact contDiff_const
  · simp only [Matrix.updateRow_ne hrs]; exact hJ r s γ

private lemma contDiff_coeff_rename_inl {d : ℕ} {F : (Fin d → ℝ) → MvPowerSeries (Fin d) ℝ}
    (hF : ∀ α, ContDiff ℝ ⊤ (fun q ↦ MvPowerSeries.coeff α (F q))) :
    ∀ α : Fin d ⊕ Fin d →₀ ℕ, ContDiff ℝ ⊤ (fun x : (Fin d ⊕ Fin d) → ℝ ↦
      MvPowerSeries.coeff α (MvPowerSeries.rename Sum.inl (F (x ∘ Sum.inl)))) := by
  intro α; simp only [MvPowerSeries.coeff_rename]
  exact ContDiff.sum fun β _ ↦ (hF β).comp (contDiff_pi.mpr fun a ↦
    contDiff_apply ℝ (fun _ : Fin d ⊕ Fin d ↦ ℝ) (Sum.inl a))

private lemma coeff_single_mul {κ : Type*} (f g : MvPowerSeries κ ℝ) (j : κ) :
    MvPowerSeries.coeff (Finsupp.single j 1) (f * g) =
      MvPowerSeries.constantCoeff f * MvPowerSeries.coeff (Finsupp.single j 1) g +
        MvPowerSeries.constantCoeff g * MvPowerSeries.coeff (Finsupp.single j 1) f := by
  have hconst : ∀ h : MvPowerSeries κ ℝ, MvPowerSeries.coeff (Finsupp.single j 1) h =
      MvPowerSeries.constantCoeff (MvPowerSeries.pderiv (R := ℝ) j h) := fun h ↦ by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_pderiv]; simp
  rw [hconst (f * g), Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
    ← hconst g, ← hconst f]

private lemma coeff_single_fiberJacobianInv {d : ℕ} (φ : FormalExpMap (Fin d))
    (q : Fin d → ℝ) (b a c : Fin d) :
    MvPowerSeries.coeff (Finsupp.single c 1) (fiberJacobianInv φ q b a) =
      -MvPowerSeries.constantCoeff
        (MvPowerSeries.pderiv (R := ℝ) c (MvPowerSeries.pderiv (R := ℝ) a (φ.series q b))) := by
  have h0 : MvPowerSeries.constantCoeff
      (MvPowerSeries.pderiv (R := ℝ) c ((fiberJacobianInv φ q * fiberJacobian φ q) b a)) = 0 := by
    rw [fiberJacobianInv_mul, Matrix.one_apply]; split_ifs <;> simp
  rw [Matrix.mul_apply, map_sum] at h0
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, map_sum, Finset.sum_add_distrib]
    at h0
  have h1 : (∑ s : Fin d, MvPowerSeries.constantCoeff (fiberJacobianInv φ q b s) *
      MvPowerSeries.constantCoeff (MvPowerSeries.pderiv (R := ℝ) c (fiberJacobian φ q s a))) =
      MvPowerSeries.constantCoeff
        (MvPowerSeries.pderiv (R := ℝ) c (MvPowerSeries.pderiv (R := ℝ) a (φ.series q b))) := by
    simp only [constantCoeff_fiberJacobianInv_entry]
    rw [Finset.sum_eq_single b (fun s _ hsb ↦ by simp [Ne.symm hsb]) (fun hb ↦ by simp at hb)]
    simp [fiberJacobian_apply]
  have h2 : (∑ s : Fin d, MvPowerSeries.constantCoeff (fiberJacobian φ q s a) *
      MvPowerSeries.constantCoeff
        (MvPowerSeries.pderiv (R := ℝ) c (fiberJacobianInv φ q b s))) =
      MvPowerSeries.coeff (Finsupp.single c 1) (fiberJacobianInv φ q b a) := by
    have hdiag : ∀ s : Fin d, MvPowerSeries.constantCoeff (fiberJacobian φ q s a) =
        if s = a then 1 else 0 := fun s ↦ by
      simpa [Matrix.one_apply] using congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M s a)
        (constantCoeff_fiberJacobian φ q)
    simp only [hdiag]
    rw [Finset.sum_eq_single a (fun s _ hsa ↦ by simp [hsa]) (fun ha ↦ by simp at ha)]
    simp [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_pderiv]
  rw [h1, h2] at h0; linarith

/-- Vertical fiber factor in the cotangent bundle lift of a formal exponential map. -/
def cotangentLiftInrFactor {d : ℕ} (φ : FormalExpMap (Fin d))
    (x : (Fin d ⊕ Fin d) → ℝ) (b : Fin d) : MvPowerSeries (Fin d ⊕ Fin d) ℝ :=
  MvPowerSeries.C (x (Sum.inr b)) + MvPowerSeries.X (Sum.inr b) +
    ∑ k : Fin d, ∑ c : Fin d, MvPowerSeries.C (x (Sum.inr k) * MvPowerSeries.constantCoeff
      (MvPowerSeries.pderiv (R := ℝ) c
        (MvPowerSeries.pderiv (R := ℝ) b (φ.series (x ∘ Sum.inl) k)))) *
      MvPowerSeries.X (Sum.inl c)

private lemma cotangentLift_smooth_inr {d : ℕ} (φ : FormalExpMap (Fin d)) (a : Fin d)
    (α : Fin d ⊕ Fin d →₀ ℕ) :
    ContDiff ℝ ⊤ (fun x : (Fin d ⊕ Fin d) → ℝ ↦ MvPowerSeries.coeff α (∑ b : Fin d,
      MvPowerSeries.rename Sum.inl (fiberJacobianInv φ (x ∘ Sum.inl) b a) *
        cotangentLiftInrFactor φ x b)) := by
  simp only [map_sum]
  refine ContDiff.sum fun b _ ↦ contDiff_coeff_mul
    (contDiff_coeff_rename_inl (contDiff_coeff_fiberJacobianInv φ b a)) (fun β ↦ ?_) α
  simp only [cotangentLiftInrFactor, map_add, map_sum, MvPowerSeries.coeff_C_mul,
    MvPowerSeries.coeff_C, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    MvPowerSeries.coeff_pderiv, zero_add, Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, mul_one]
  refine ContDiff.add (ContDiff.add ?_ contDiff_const)
    (ContDiff.sum fun k _ ↦ ContDiff.sum fun c _ ↦ ContDiff.mul ?_ contDiff_const)
  · split_ifs <;> [exact contDiff_apply ℝ (fun _ : Fin d ⊕ Fin d ↦ ℝ) (Sum.inr b);
      exact contDiff_const]
  · refine (contDiff_apply ℝ (fun _ : Fin d ⊕ Fin d ↦ ℝ) (Sum.inr k)).mul ?_
    have hcomp : ContDiff ℝ ⊤ (fun x : (Fin d ⊕ Fin d) → ℝ ↦ x ∘ Sum.inl) :=
      contDiff_pi.mpr fun m ↦ contDiff_apply ℝ (fun _ : Fin d ⊕ Fin d ↦ ℝ) (Sum.inl m)
    exact ((φ.smooth_coeff k (Finsupp.single c 1 + Finsupp.single b 1)).mul
      contDiff_const).comp hcomp

private lemma cotangentLift_linear_inr {d : ℕ} (φ : FormalExpMap (Fin d))
    (x : (Fin d ⊕ Fin d) → ℝ) (a : Fin d) (j : Fin d ⊕ Fin d) :
    MvPowerSeries.coeff (Finsupp.single j 1) (∑ b : Fin d,
      MvPowerSeries.rename Sum.inl (fiberJacobianInv φ (x ∘ Sum.inl) b a) *
        cotangentLiftInrFactor φ x b) = if Sum.inr a = j then 1 else 0 := by
  have hGcc : ∀ b, MvPowerSeries.constantCoeff (cotangentLiftInrFactor φ x b) = x (Sum.inr b) :=
    fun b ↦ by simp [cotangentLiftInrFactor]
  have hdiag : ∀ b, MvPowerSeries.constantCoeff (fiberJacobianInv φ (x ∘ Sum.inl) b a) =
      if b = a then 1 else 0 := fun b ↦ constantCoeff_fiberJacobianInv_entry φ (x ∘ Sum.inl) b a
  cases j with
  | inl m =>
    have hGl : ∀ b, MvPowerSeries.coeff (Finsupp.single (Sum.inl m) 1)
        (cotangentLiftInrFactor φ x b) = ∑ k : Fin d, x (Sum.inr k) * MvPowerSeries.constantCoeff
          (MvPowerSeries.pderiv (R := ℝ) m
            (MvPowerSeries.pderiv (R := ℝ) b (φ.series (x ∘ Sum.inl) k))) := fun b ↦ by
      simp only [cotangentLiftInrFactor, map_add, map_sum, MvPowerSeries.coeff_C_mul,
        MvPowerSeries.coeff_C_of_ne_zero (by simp : Finsupp.single (Sum.inl m) 1 ≠ 0),
        MvPowerSeries.coeff_X, Finsupp.single_left_inj one_ne_zero, zero_add,
        reduceCtorEq, ↓reduceIte, Sum.inl.injEq]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single m (fun c _ hcm ↦ by simp [Ne.symm hcm]) (fun hm ↦ by simp at hm)]
      simp
    have hren : ∀ b, MvPowerSeries.coeff (Finsupp.single (Sum.inl m) 1)
        (MvPowerSeries.rename Sum.inl (fiberJacobianInv φ (x ∘ Sum.inl) b a)) =
        -MvPowerSeries.constantCoeff (MvPowerSeries.pderiv (R := ℝ) m
          (MvPowerSeries.pderiv (R := ℝ) a (φ.series (x ∘ Sum.inl) b))) := fun b ↦ by
      rw [coeff_single_rename_inl]; exact coeff_single_fiberJacobianInv φ (x ∘ Sum.inl) b a m
    simp only [map_sum, coeff_single_mul, MvPowerSeries.constantCoeff_rename, hdiag, hGl, hGcc,
      hren, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    rw [Finset.sum_eq_single a (fun b _ hba ↦ by simp [hba]) (fun ha ↦ by simp at ha)]
    simp
  | inr m =>
    have hGr : ∀ b, MvPowerSeries.coeff (Finsupp.single (Sum.inr m) 1)
        (cotangentLiftInrFactor φ x b) = if m = b then 1 else 0 := fun b ↦ by
      simp only [cotangentLiftInrFactor, map_add, map_sum, MvPowerSeries.coeff_C_mul,
        MvPowerSeries.coeff_C_of_ne_zero (by simp : Finsupp.single (Sum.inr m) 1 ≠ 0),
        MvPowerSeries.coeff_X, Finsupp.single_left_inj one_ne_zero, zero_add,
        reduceCtorEq, ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero, Sum.inr.injEq]
    have hren : ∀ b, MvPowerSeries.coeff (Finsupp.single (Sum.inr m) 1)
        (MvPowerSeries.rename Sum.inl (fiberJacobianInv φ (x ∘ Sum.inl) b a)) = 0 := fun b ↦
      MvPowerSeries.coeff_rename_eq_zero Sum.inl _
        (notMem_range_mapDomain_inl (by simp : (Finsupp.single (Sum.inr m) 1) (Sum.inr m) ≠ 0))
    simp only [map_sum, coeff_single_mul, MvPowerSeries.constantCoeff_rename, hdiag, hGr, hGcc,
      hren, mul_zero, add_zero]
    rw [Finset.sum_eq_single a (fun b _ hba ↦ by simp [hba]) (fun ha ↦ by simp at ha)]
    simp [eq_comm]

/-- Cotangent bundle lift `φ̄` of a formal exponential map `φ` on `ℝ^d` to `T^* ℝ^d ≅ ℝ^(2d)`. -/
def cotangentLift {d : ℕ} (φ : FormalExpMap (Fin d)) : FormalExpMap (Fin d ⊕ Fin d) where
  series x
    | Sum.inl a => MvPowerSeries.rename Sum.inl (φ.series (x ∘ Sum.inl) a)
    | Sum.inr a => ∑ b : Fin d,
        MvPowerSeries.rename Sum.inl (fiberJacobianInv φ (x ∘ Sum.inl) b a) *
          cotangentLiftInrFactor φ x b
  smooth_coeff i α := by
    cases i with
    | inl a => exact contDiff_coeff_rename_inl (φ.smooth_coeff a) α
    | inr a => exact cotangentLift_smooth_inr φ a α
  constantCoeff_eq x i := by
    cases i with
    | inl a => simp [φ.constantCoeff_eq]
    | inr a =>
      simp only [map_sum, map_mul, MvPowerSeries.constantCoeff_rename,
        constantCoeff_fiberJacobianInv_entry, cotangentLiftInrFactor, map_add,
        MvPowerSeries.constantCoeff_C, MvPowerSeries.constantCoeff_X, add_zero]
      rw [Finset.sum_eq_single a (fun b _ hba ↦ by simp [hba]) (fun ha ↦ by simp at ha)]
      simp
  linear_eq x i j := by
    cases i with
    | inl a =>
      dsimp only
      cases j with
      | inl m => rw [coeff_single_rename_inl]; simpa using φ.linear_eq (x ∘ Sum.inl) a m
      | inr m =>
        rw [MvPowerSeries.coeff_rename_eq_zero Sum.inl _
          (notMem_range_mapDomain_inl (by simp : (Finsupp.single (Sum.inr m) 1) (Sum.inr m) ≠ 0))]
        simp
    | inr a => exact cotangentLift_linear_inr φ x a j

@[simp] theorem cotangentLift_series_inl {d : ℕ} (φ : FormalExpMap (Fin d))
    (x : (Fin d ⊕ Fin d) → ℝ) (a : Fin d) :
    (cotangentLift φ).series x (Sum.inl a) =
      MvPowerSeries.rename Sum.inl (φ.series (x ∘ Sum.inl) a) := rfl

@[simp] theorem cotangentLift_series_inr {d : ℕ} (φ : FormalExpMap (Fin d))
    (x : (Fin d ⊕ Fin d) → ℝ) (a : Fin d) :
    (cotangentLift φ).series x (Sum.inr a) = ∑ b : Fin d,
      MvPowerSeries.rename Sum.inl (fiberJacobianInv φ (x ∘ Sum.inl) b a) *
        cotangentLiftInrFactor φ x b := rfl

private lemma hasFiberDegZero_rename_inl {d : ℕ} (σ : MvPowerSeries (Fin d) ℝ) :
    HasFiberDegZero (Sum.isRight : Fin d ⊕ Fin d → Bool) (MvPowerSeries.rename Sum.inl σ) := by
  intro α hα
  have hex : ∃ b : Fin d, α (Sum.inr b) ≠ 0 := by
    by_contra hnone; push Not at hnone
    have h0 : (∑ i : Fin d ⊕ Fin d, if i.isRight then α i else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by cases i <;> simp [hnone]
    omega
  obtain ⟨b, hb⟩ := hex
  exact MvPowerSeries.coeff_rename_eq_zero Sum.inl _ (notMem_range_mapDomain_inl hb)

/-- The base (`Sum.inl`) components of `cotangentLift φ` have degree `0` in `p̄`. -/
theorem cotangentLift_hasFiberDegZero_inl {d : ℕ} (φ : FormalExpMap (Fin d))
    (x : (Fin d ⊕ Fin d) → ℝ) (a : Fin d) :
    HasFiberDegZero Sum.isRight ((cotangentLift φ).series x (Sum.inl a)) := by
  rw [cotangentLift_series_inl]; exact hasFiberDegZero_rename_inl _

/-- Every component of `cotangentLift φ` has degree at most `1` in `p̄`. -/
theorem cotangentLift_hasFiberDegLeOne {d : ℕ} (φ : FormalExpMap (Fin d))
    (x : (Fin d ⊕ Fin d) → ℝ) (i : Fin d ⊕ Fin d) :
    HasFiberDegLeOne Sum.isRight ((cotangentLift φ).series x i) := by
  cases i with
  | inl a => exact (cotangentLift_hasFiberDegZero_inl φ x a).le_one
  | inr a =>
    rw [cotangentLift_series_inr]
    refine HasFiberDegLeOne.sum fun b _ ↦
      HasFiberDegZero.mul_le_one (hasFiberDegZero_rename_inl _) ?_
    refine HasFiberDegLeOne.add
      (HasFiberDegLeOne.add (HasFiberDegZero.C _ _).le_one (HasFiberDegLeOne.X _ _)) ?_
    exact HasFiberDegLeOne.sum fun k _ ↦ HasFiberDegLeOne.sum fun c _ ↦
      (HasFiberDegZero.mul (HasFiberDegZero.C _ _) (HasFiberDegZero.X_of_false rfl)).le_one

private lemma baseDeriv_hasFiberDegZero {ι : Type*} [Fintype ι] [DecidableEq ι] {P : ι → Bool}
    (l : ι) {σ : (ι → ℝ) → MvPowerSeries ι ℝ} (hσ : ∀ x', HasFiberDegZero P (σ x'))
    (x : ι → ℝ) : HasFiberDegZero P (baseDeriv l σ x) := fun α hα ↦ by
  rw [coeff_baseDeriv, show (fun x' ↦ MvPowerSeries.coeff α (σ x')) = 0 from
    funext fun x' ↦ hσ x' α hα]; simp

private lemma baseDeriv_hasFiberDegLeOne {ι : Type*} [Fintype ι] [DecidableEq ι] {P : ι → Bool}
    (l : ι) {σ : (ι → ℝ) → MvPowerSeries ι ℝ} (hσ : ∀ x', HasFiberDegLeOne P (σ x'))
    (x : ι → ℝ) : HasFiberDegLeOne P (baseDeriv l σ x) := fun α hα ↦ by
  rw [coeff_baseDeriv, show (fun x' ↦ MvPowerSeries.coeff α (σ x')) = 0 from
    funext fun x' ↦ hσ x' α hα]; simp

private lemma hasFiberDegZero_prod {ι τ : Type*} [Fintype ι] {P : ι → Bool}
    (s : Finset τ) (f : τ → MvPowerSeries ι ℝ)
    (hf : ∀ t ∈ s, HasFiberDegZero P (f t)) : HasFiberDegZero P (∏ t ∈ s, f t) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact HasFiberDegZero.C P 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact HasFiberDegZero.mul (hf a (Finset.mem_insert_self a s))
      (ih fun t ht ↦ hf t (Finset.mem_insert_of_mem ht))

private lemma hasFiberDegZero_det {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {P : ι → Bool} (M : Matrix κ κ (MvPowerSeries ι ℝ)) (hM : ∀ i j, HasFiberDegZero P (M i j)) :
    HasFiberDegZero P M.det := by
  rw [Matrix.det_apply]
  refine HasFiberDegZero.sum fun π _ ↦ ?_
  have hz : (Equiv.Perm.sign π • ∏ i : κ, M (π i) i) =
      ((Equiv.Perm.sign π : ℤ) : ℝ) • ∏ i : κ, M (π i) i := by
    ext α; rw [Units.smul_def, map_zsmul, MvPowerSeries.coeff_smul, zsmul_eq_mul]
  rw [hz]; exact HasFiberDegZero.smul _ (hasFiberDegZero_prod Finset.univ _ fun i _ ↦ hM (π i) i)

private lemma hasFiberDegZero_matrixInv {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {P : ι → Bool} (M : Matrix κ κ (MvPowerSeries ι ℝ))
    (hM : ∀ i j, HasFiberDegZero P (M i j)) (hdet : IsUnit M.det) :
    ∀ i j, HasFiberDegZero P (M⁻¹ i j) := fun i j ↦ by
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, ringInverse_eq_inv_of_isUnit hdet]
  refine HasFiberDegZero.mul (HasFiberDegZero.inv (hasFiberDegZero_det M hM)) ?_
  rw [Matrix.adjugate_apply]
  refine hasFiberDegZero_det (M.updateRow j (Pi.single i 1)) fun r s ↦ ?_
  by_cases hr : r = j
  · subst hr; rw [Matrix.updateRow_self, Pi.single_apply]
    split_ifs <;> [exact HasFiberDegZero.C P 1; simpa using HasFiberDegZero.C P 0]
  · rw [Matrix.updateRow_ne hr]; exact hM r s

/-- Every component `(R̄)^j_l` of the lifted Grothendieck connection 1-form has degree at most `1`
in the vertical fiber variables `p̄` (`Sum.isRight`). -/
theorem grothendieckR_cotangentLift_hasFiberDegLeOne {d : ℕ} (φ : FormalExpMap (Fin d))
    (x : (Fin d ⊕ Fin d) → ℝ) (l j : Fin d ⊕ Fin d) :
    HasFiberDegLeOne Sum.isRight (grothendieckR (cotangentLift φ) x l j) := by
  let Φ := cotangentLift φ
  let J := fiberJacobian Φ x
  let A : Matrix (Fin d) (Fin d) _ := fun a b ↦ J (Sum.inl a) (Sum.inl b)
  let C : Matrix (Fin d) (Fin d) _ := fun a b ↦ J (Sum.inr a) (Sum.inl b)
  let D : Matrix (Fin d) (Fin d) _ := fun a b ↦ J (Sum.inr a) (Sum.inr b)
  have hA0 : ∀ a b, HasFiberDegZero Sum.isRight (A a b) := fun a b ↦
    hasFiberDegZero_pderiv_nonP (cotangentLift_hasFiberDegZero_inl φ x a) rfl
  have hD0 : ∀ a b, HasFiberDegZero Sum.isRight (D a b) := fun a b ↦
    (cotangentLift_hasFiberDegLeOne φ x (Sum.inr a)).pderiv_P rfl
  have hC1 : ∀ a b, HasFiberDegLeOne Sum.isRight (C a b) := fun a b ↦
    (cotangentLift_hasFiberDegLeOne φ x (Sum.inr a)).pderiv_nonP rfl
  have hB0 : ∀ a b, J (Sum.inl a) (Sum.inr b) = 0 := fun a b ↦
    (cotangentLift_hasFiberDegZero_inl φ x a).pderiv_P rfl
  have hJ_blocks : J = Matrix.fromBlocks A 0 C D := by
    apply Matrix.ext; intro r s; cases r <;> cases s
    · rfl
    · simpa [Matrix.fromBlocks] using hB0 _ _
    · rfl
    · rfl
  have hA_cc : A.map MvPowerSeries.constantCoeff = 1 := by
    apply Matrix.ext; intro a b; rw [Matrix.map_apply]
    simpa [A, J, Matrix.one_apply] using congrArg
      (fun M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ ↦ M (Sum.inl a) (Sum.inl b))
      (constantCoeff_fiberJacobian Φ x)
  have hD_cc : D.map MvPowerSeries.constantCoeff = 1 := by
    apply Matrix.ext; intro a b; rw [Matrix.map_apply]
    simpa [D, J, Matrix.one_apply] using congrArg
      (fun M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ ↦ M (Sum.inr a) (Sum.inr b))
      (constantCoeff_fiberJacobian Φ x)
  have hAdet := isUnit_det_of_map_constantCoeff_eq_one A hA_cc
  have hDdet := isUnit_det_of_map_constantCoeff_eq_one D hD_cc
  let K : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) _ := Matrix.fromBlocks A⁻¹ 0 (-D⁻¹ * C * A⁻¹) D⁻¹
  have hJK : J * K = 1 := by
    rw [hJ_blocks, Matrix.fromBlocks_multiply, Matrix.mul_nonsing_inv A hAdet,
      Matrix.mul_nonsing_inv D hDdet]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    have hbl : C * A⁻¹ + D * (-D⁻¹ * C * A⁻¹) = 0 := by
      calc C * A⁻¹ + D * (-D⁻¹ * C * A⁻¹)
          = C * A⁻¹ - (D * D⁻¹) * (C * A⁻¹) := by
            simp only [Matrix.neg_mul, Matrix.mul_neg, sub_eq_add_neg, Matrix.mul_assoc]
        _ = 0 := by rw [Matrix.mul_nonsing_inv D hDdet, Matrix.one_mul, sub_self]
    rw [hbl, Matrix.fromBlocks_one]
  have hJinv : fiberJacobianInv Φ x = K := by
    calc fiberJacobianInv Φ x = fiberJacobianInv Φ x * (J * K) := by rw [hJK, Matrix.mul_one]
      _ = (fiberJacobianInv Φ x * J) * K := (Matrix.mul_assoc _ _ _).symm
      _ = K := by rw [fiberJacobianInv_mul Φ x, Matrix.one_mul]
  have hAinv0 := hasFiberDegZero_matrixInv A hA0 hAdet
  have hDinv0 := hasFiberDegZero_matrixInv D hD0 hDdet
  have hK21 : ∀ a b, HasFiberDegLeOne Sum.isRight ((-D⁻¹ * C * A⁻¹) a b) := fun a b ↦ by
    simp only [Matrix.neg_mul, Matrix.neg_apply, Matrix.mul_apply]
    refine HasFiberDegLeOne.sum fun m _ ↦ ?_
    rw [mul_comm]
    exact HasFiberDegZero.mul_le_one (hAinv0 m b) (HasFiberDegLeOne.neg
      (HasFiberDegLeOne.sum fun r _ ↦ HasFiberDegZero.mul_le_one (hDinv0 a r) (hC1 r m)))
  rw [grothendieckR]; refine HasFiberDegLeOne.neg (HasFiberDegLeOne.sum fun k _ ↦ ?_); rw [hJinv]
  cases j with
  | inl ja =>
    cases k with
    | inl ka => exact (HasFiberDegZero.mul (hAinv0 ja ka)
        (baseDeriv_hasFiberDegZero l (fun x' ↦ cotangentLift_hasFiberDegZero_inl φ x' ka) x)).le_one
    | inr ka =>
      have hk0 : K (Sum.inl ja) (Sum.inr ka) = 0 := rfl
      rw [hk0, zero_mul]; simpa using (HasFiberDegZero.C _ 0).le_one
  | inr ja =>
    cases k with
    | inl ka =>
      rw [mul_comm]
      exact HasFiberDegZero.mul_le_one
        (baseDeriv_hasFiberDegZero l (fun x' ↦ cotangentLift_hasFiberDegZero_inl φ x' ka) x)
        (hK21 ja ka)
    | inr ka =>
      change HasFiberDegLeOne Sum.isRight (D⁻¹ ja ka * _)
      exact HasFiberDegZero.mul_le_one (hDinv0 ja ka)
        (baseDeriv_hasFiberDegLeOne l (fun x' ↦ cotangentLift_hasFiberDegLeOne φ x' (Sum.inr ka)) x)

/-- Any iterated formal partial derivative of `(R̄)^j_l` with at least two `p̄` (`Sum.isRight`)
derivatives vanishes identically. -/
theorem iterPDeriv_grothendieckR_cotangentLift_eq_zero {d : ℕ} (φ : FormalExpMap (Fin d))
    (x : (Fin d ⊕ Fin d) → ℝ) (l j : Fin d ⊕ Fin d) {idxs : List (Fin d ⊕ Fin d)}
    (hidxs : 2 ≤ (idxs.filter Sum.isRight).length) :
    iterPDeriv idxs (grothendieckR (cotangentLift φ) x l j) = 0 :=
  iterPDeriv_eq_zero_of_hasFiberDegLeOne (grothendieckR_cotangentLift_hasFiberDegLeOne φ x l j)
    hidxs
end CotangentLift

end Papers.arxiv_1912_08742

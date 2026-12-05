module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter J. Grabner, "Purity results for some
   arithmetically defined measures", arXiv:1908.09023 (v3), https://arxiv.org/abs/1908.09023.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import PaperLib.NumberTheory.AlgebraicIntegers.PowerSum
public import TauCeti.NumberTheory.Pisot.Basic

import PaperLib.NumberTheory.AlgebraicIntegers.PisotSalem
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.UniformConvergence
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.NumberTheory.Height.Counting

/-!
# Pisot Algebra, Torus Fourier Uniqueness, Vandermonde Lift, and Companion Toral Endomorphism

This module develops the Pisot-algebraic, harmonic-analytic, Minkowski-space, and toral-dynamical
foundations in Lean with standard axioms for digital measures associated with Pisot numbers:

1. **Pisot degree, $\mathbb{Z}[\beta]$ power basis, Galois conjugates, and trace contraction**:
   the minimal polynomial degree `pisotDegree`, the $\mathbb{Z}$-basis expansion `pisotLinearComb`
   of $\mathbb{Z}[\beta]$, the Galois conjugate root set `pisotConjugates` with complex-conjugation
   invariance and uniform strict contraction inside the open unit disk, Newton power-sum integer
   traces `pisotPowerTrace`, and convergence $\beta^n \bmod 1 \to 0$ on `UnitAddCircle`.
2. **Bounded-conjugate finiteness in $\mathbb{Z}[\beta]$ and $\mathbb{Q}(\beta)$**:
   equality of the simple intermediate field $\mathbb{Q}(\beta)$ and subalgebra $\mathbb{Q}[\beta]$,
   denominator clearing into $\mathbb{Z}[\beta]$, and Northcott house finiteness for bounded orbits
   $z = \beta^n x_0 - \sum_{k < m} c_k \beta^k$ with bounded integer digits.
3. **Multidimensional torus Fourier uniqueness and Euclidean absolute-continuity pullback**:
   the quotient homomorphism `torusQuot` from $\mathbb{R}^r$ to $\mathbb{T}^r$, torus Fourier
   coefficients `torusFourierCoeff`, weak-convergence and Haar-uniqueness criteria on
   `UnitAddTorus (Fin r)`, Lebesgue absolute continuity of Borel measures on $\mathbb{R}^r$ whose
   torus projection is Haar measure, and coordinate-projection preservation of absolute continuity.
4. **Galois-conjugate Minkowski subspace and Vandermonde isomorphism**:
   the conjugation-invariant real subspace `pisotConjugateSubspace`, the Vandermonde linear
   isomorphism `pisotRhoEquiv` onto $\mathbb{R}^r$, the dominant $\beta$-coordinate projection
   `pisotBetaCoord`, and pullback of Lebesgue absolute continuity to the $\beta$-coordinate
   pushforward.
5. **Companion hyperbolic toral endomorphism**:
   the minimal-equation coefficients `pisotMinpolyCoeff`, the companion linear endomorphism
   `pisotCompanionLinear` on $\mathbb{R}^r$, diagonal conjugate multiplication `pisotMulConj` on
   `pisotConjugateSubspace` intertwined with `pisotCompanionLinear` via `pisotRho`, and the
   induced continuous additive toral endomorphism `pisotToralMap` on $\mathbb{T}^r$.

## Main declarations

- `Papers.arxiv_1908_09023.pisotDegree`, `Papers.arxiv_1908_09023.pisotLinearComb`,
  `Papers.arxiv_1908_09023.pisotLinearComb_eq_zero_iff`,
  `Papers.arxiv_1908_09023.exists_pisotLinearComb_of_mem_adjoin`: Pisot degree and canonical
  $\mathbb{Z}$-linear power basis of $\mathbb{Z}[\beta]$.
- `Papers.arxiv_1908_09023.pisotConjugates`, `Papers.arxiv_1908_09023.pisotPowerTrace`,
  `Papers.arxiv_1908_09023.exists_int_tendsto_pow_sub`,
  `Papers.arxiv_1908_09023.tendsto_coe_pow_unitAddCircle`: Galois conjugates, integer power-sum
  traces, and $\beta^n \bmod 1 \to 0$.
- `Papers.arxiv_1908_09023.coe_intermediateField_adjoin_eq_adjoin`,
  `Papers.arxiv_1908_09023.exists_pos_nat_mul_mem_adjoin_int`,
  `Papers.arxiv_1908_09023.finite_pisot_bounded_orbit`,
  `Papers.arxiv_1908_09023.finite_pisot_rat_bounded_orbit`:
  $\mathbb{Q}(\beta) = \mathbb{Q}[\beta]$, denominator clearing, and bounded-conjugate finiteness.
- `Papers.arxiv_1908_09023.torusQuot`, `Papers.arxiv_1908_09023.torusFourierCoeff`,
  `Papers.arxiv_1908_09023.tendsto_iff_forall_torusFourierCoeff_tendsto`,
  `Papers.arxiv_1908_09023.eq_volume_iff_forall_torusFourierCoeff_eq_zero`,
  `Papers.arxiv_1908_09023.absolutelyContinuous_of_map_torusQuot_eq_volume`,
  `Papers.arxiv_1908_09023.absolutelyContinuous_map_eval`: torus Fourier uniqueness and Lebesgue
  absolute-continuity pullback on $\mathbb{R}^r$.
- `Papers.arxiv_1908_09023.pisotConjugateSubspace`, `Papers.arxiv_1908_09023.pisotRho`,
  `Papers.arxiv_1908_09023.pisotRhoEquiv`, `Papers.arxiv_1908_09023.pisotBetaCoord`,
  `Papers.arxiv_1908_09023.absolutelyContinuous_map_pisotBetaCoord_of_map_torusQuot_pisotRho`:
  Minkowski Galois-conjugate space, Vandermonde isomorphism, and $\beta$-coordinate absolute
  continuity.
- `Papers.arxiv_1908_09023.pisotMinpolyCoeff`,
  `Papers.arxiv_1908_09023.pow_pisotDegree_eq_sum_pisotMinpolyCoeff`,
  `Papers.arxiv_1908_09023.pisotCompanionLinear`, `Papers.arxiv_1908_09023.pisotMulConj`,
  `Papers.arxiv_1908_09023.pisotRho_pisotMulConj`, `Papers.arxiv_1908_09023.pisotToralMap`,
  `Papers.arxiv_1908_09023.torusQuot_pisotCompanionLinear`,
  `Papers.arxiv_1908_09023.torusQuot_pisotRho_pisotMulConj`: companion hyperbolic toral
  endomorphism and Vandermonde/quotient intertwining identities.

## Source correspondence

- Peter J. Grabner, *Purity results for some arithmetically defined measures*, `arXiv:1908.09023v3`
  (`Sofic.tex`):
  - Section 1 (lines 75–76) and Section 6 (lines 771–775, 790–814): Pisot power traces,
    $\beta^n \bmod 1 \to 0$, and $\mathbb{Z}[\beta]$ basis representation.
  - Section 5, proofs of Lemma 2 and Lemma 3 (lines 545–608): denominator clearing from
    $\mathbb{Q}(\beta)$ into $\frac{1}{N}\mathbb{Z}[\beta]$ and finiteness of algebraic integers of
    bounded house in $\mathbb{Q}(\beta)$.
  - Section 6, Remark 4 (lines 815–833): companion hyperbolic toral endomorphism
    $B : \mathbb{T}^r \to \mathbb{T}^r$ determined by the minimal equation
    $\beta^r = a_{r-1}\beta^{r-1} + \cdots + a_1\beta + a_0$.
  - Section 6, proofs of Theorem 4 and Theorem 5 (lines 790–874): Fourier uniqueness on
    $\mathbb{T}^r$, Minkowski embedding into $\mathbb{R}^s \times \mathbb{C}^t$, Vandermonde
    isomorphism $\rho$, and absolute continuity of the first-coordinate projection.
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial Set Topology
open scoped BigOperators ComplexConjugate ENNReal IntermediateField

namespace Papers.arxiv_1908_09023

/-! ### Section 1: Pisot degree, `ℤ[β]` basis, Galois conjugates, and trace contraction -/

/-- The algebraic degree `[ℚ(β) : ℚ]` of a real number `β`, defined as `(minpoly ℚ β).natDegree`. -/
def pisotDegree (β : ℝ) : ℕ :=
  (minpoly ℚ β).natDegree

/-- Definitional unfolding of `pisotDegree`. -/
theorem pisotDegree_def (β : ℝ) : pisotDegree β = (minpoly ℚ β).natDegree := by
  rfl

/-- Every Pisot number has strictly positive algebraic degree. -/
theorem pisotDegree_pos {β : ℝ} (hβ : TauCeti.IsPisot β) : 0 < pisotDegree β :=
  minpoly.natDegree_pos hβ.isIntegral.tower_top

/-- The algebraic degree of a Pisot number is nonzero. -/
theorem pisotDegree_ne_zero {β : ℝ} (hβ : TauCeti.IsPisot β) : pisotDegree β ≠ 0 :=
  (pisotDegree_pos hβ).ne'

/-- For a Pisot number `β`, `pisotDegree β` coincides with `(minpoly ℤ β).natDegree`. -/
theorem pisotDegree_eq_natDegree_minpoly_int {β : ℝ} (hβ : TauCeti.IsPisot β) :
    pisotDegree β = (minpoly ℤ β).natDegree :=
  hβ.isIntegral.natDegree_minpoly_rat_eq

/-- Evaluation of an integer coefficient tuple `m : Fin (pisotDegree β) → ℤ` on the power basis
`1, β, …, β ^ (r - 1)`. -/
def pisotLinearComb (β : ℝ) (m : Fin (pisotDegree β) → ℤ) : ℝ :=
  ∑ q : Fin (pisotDegree β), (m q : ℝ) * β ^ (q : ℕ)

/-- Definitional unfolding of `pisotLinearComb`. -/
theorem pisotLinearComb_def (β : ℝ) (m : Fin (pisotDegree β) → ℤ) :
    pisotLinearComb β m = ∑ q : Fin (pisotDegree β), (m q : ℝ) * β ^ (q : ℕ) := by
  rfl

/-- `pisotLinearComb` maps the zero tuple to `0`. -/
@[simp, grind =]
theorem pisotLinearComb_zero (β : ℝ) : pisotLinearComb β 0 = 0 := by
  simp [pisotLinearComb_def]

/-- Additivity of `pisotLinearComb` in the integer coefficient tuple. -/
@[simp, grind =]
theorem pisotLinearComb_add (β : ℝ) (m₁ m₂ : Fin (pisotDegree β) → ℤ) :
    pisotLinearComb β (m₁ + m₂) = pisotLinearComb β m₁ + pisotLinearComb β m₂ := by
  simp [pisotLinearComb_def, ← Finset.sum_add_distrib, add_mul]

/-- Negation compatibility of `pisotLinearComb`. -/
@[simp, grind =]
theorem pisotLinearComb_neg (β : ℝ) (m : Fin (pisotDegree β) → ℤ) :
    pisotLinearComb β (-m) = -pisotLinearComb β m := by
  simp [pisotLinearComb_def, Finset.sum_neg_distrib]

/-- Subtraction compatibility of `pisotLinearComb`. -/
@[simp, grind =]
theorem pisotLinearComb_sub (β : ℝ) (m₁ m₂ : Fin (pisotDegree β) → ℤ) :
    pisotLinearComb β (m₁ - m₂) = pisotLinearComb β m₁ - pisotLinearComb β m₂ := by
  rw [sub_eq_add_neg, pisotLinearComb_add, pisotLinearComb_neg, sub_eq_add_neg]

/-- Every integer linear combination `pisotLinearComb β m` belongs to `ℤ[β]`. -/
theorem pisotLinearComb_mem_adjoin (β : ℝ) (m : Fin (pisotDegree β) → ℤ) :
    pisotLinearComb β m ∈ Algebra.adjoin ℤ ({β} : Set ℝ) := by
  rw [pisotLinearComb_def]
  refine Subalgebra.sum_mem _ fun q _ ↦ ?_
  have hβ_mem : β ∈ Algebra.adjoin ℤ ({β} : Set ℝ) := Algebra.self_mem_adjoin_singleton ℤ β
  simpa [zsmul_eq_mul] using Subalgebra.zsmul_mem _ (Subalgebra.pow_mem _ hβ_mem (q : ℕ)) (m q)

/-- For a Pisot number `β`, `pisotLinearComb β m = 0` if and only if `m = 0`. -/
@[simp, grind =]
theorem pisotLinearComb_eq_zero_iff {β : ℝ} (hβ : TauCeti.IsPisot β)
    (m : Fin (pisotDegree β) → ℤ) :
    pisotLinearComb β m = 0 ↔ m = 0 := by
  refine ⟨fun h ↦ ?_, fun hm ↦ by simp [hm]⟩
  let P : ℤ[X] := ∑ q : Fin (pisotDegree β), C (m q) * X ^ (q : ℕ)
  have haeval : aeval β P = 0 := by
    simpa [P, pisotLinearComb_def, map_sum] using h
  have hdvd : minpoly ℤ β ∣ P := minpoly.isIntegrallyClosed_dvd hβ.isIntegral haeval
  have hcoeff_high : ∀ k : ℕ, pisotDegree β ≤ k → P.coeff k = 0 := by
    intro k hk
    simp only [P, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    rw [ite_eq_right (by omega : ¬(k = (q : ℕ))), mul_zero]
  have hP0 : P = 0 := by
    by_contra hP
    have hdeg_le : pisotDegree β ≤ P.natDegree := by
      rw [pisotDegree_eq_natDegree_minpoly_int hβ]
      exact natDegree_le_of_dvd hdvd hP
    exact leadingCoeff_ne_zero.mpr hP (hcoeff_high P.natDegree hdeg_le)
  ext q
  have hq : P.coeff (q : ℕ) = m q := by
    simp only [P, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    rw [Finset.sum_eq_single q]
    · simp
    · intro j _ hj
      have hne : ¬((q : ℕ) = (j : ℕ)) := Fin.val_ne_of_ne hj.symm
      rw [ite_eq_right hne, mul_zero]
    · simp
  rw [hP0, coeff_zero] at hq
  exact hq.symm

/-- For a Pisot number `β`, the power-basis evaluation `pisotLinearComb β` is injective. -/
theorem pisotLinearComb_injective {β : ℝ} (hβ : TauCeti.IsPisot β) :
    Function.Injective (pisotLinearComb β) := by
  intro m₁ m₂ h
  rwa [← sub_eq_zero, ← pisotLinearComb_sub, pisotLinearComb_eq_zero_iff hβ, sub_eq_zero] at h

/-- Every element of `ℤ[β]` for a Pisot number `β` admits a representation `pisotLinearComb β m`. -/
theorem exists_pisotLinearComb_of_mem_adjoin {β : ℝ} (hβ : TauCeti.IsPisot β) {z : ℝ}
    (hz : z ∈ Algebra.adjoin ℤ ({β} : Set ℝ)) :
    ∃ m : Fin (pisotDegree β) → ℤ, z = pisotLinearComb β m := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hz
  obtain ⟨P, hP⟩ := hz
  have hP' : aeval β P = z := hP
  let M : ℤ[X] := minpoly ℤ β
  have hM_monic : M.Monic := minpoly.monic hβ.isIntegral
  have hM_deg : M.natDegree = pisotDegree β := (pisotDegree_eq_natDegree_minpoly_int hβ).symm
  have hM_ne_one : M ≠ 1 := by
    intro h1
    have h0 := pisotDegree_pos hβ
    rw [← hM_deg, h1, natDegree_one] at h0
    exact lt_irrefl 0 h0
  let R : ℤ[X] := P %ₘ M
  have hR_lt : R.natDegree < pisotDegree β :=
    hM_deg ▸ natDegree_modByMonic_lt P hM_monic hM_ne_one
  have haeval_eq : aeval β P = aeval β R := by
    have hdiv := modByMonic_eq_sub_mul_div P M
    have hP_eq : P = R + M * (P /ₘ M) := by
      dsimp [R]; linear_combination -hdiv
    rw [hP_eq, map_add, map_mul, minpoly.aeval ℤ β, zero_mul, add_zero]
  refine ⟨fun q ↦ R.coeff (q : ℕ), ?_⟩
  rw [← hP', haeval_eq, pisotLinearComb_def]
  conv_lhs => rw [R.as_sum_range' (pisotDegree β) hR_lt, map_sum]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ (R.coeff k : ℝ) * β ^ k)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp

/-- Membership in `ℤ[β]` for a Pisot number `β` is equivalent to lying in the range of
`pisotLinearComb β`. -/
theorem mem_adjoin_int_pisot_iff {β : ℝ} (hβ : TauCeti.IsPisot β) {z : ℝ} :
    z ∈ Algebra.adjoin ℤ ({β} : Set ℝ) ↔
      ∃ m : Fin (pisotDegree β) → ℤ, z = pisotLinearComb β m :=
  ⟨exists_pisotLinearComb_of_mem_adjoin hβ,
    by rintro ⟨m, rfl⟩; exact pisotLinearComb_mem_adjoin β m⟩

/-- The finite set of complex Galois conjugates of `β : ℝ`, i.e., the complex roots of
`minpoly ℚ β`. -/
def pisotConjugates (β : ℝ) : Finset ℂ :=
  ((minpoly ℚ β).aroots ℂ).toFinset

/-- Definitional unfolding of `pisotConjugates`. -/
theorem pisotConjugates_def (β : ℝ) :
    pisotConjugates β = ((minpoly ℚ β).aroots ℂ).toFinset := by
  rfl

/-- Coercing `pisotConjugates β` to `Set ℂ` yields `(minpoly ℚ β).rootSet ℂ`. -/
@[simp, grind =]
theorem coe_pisotConjugates (β : ℝ) :
    (pisotConjugates β : Set ℂ) = (minpoly ℚ β).rootSet ℂ := by
  rw [pisotConjugates_def, rootSet_def]

/-- Membership in `pisotConjugates β` is equivalent to membership in `(minpoly ℚ β).rootSet ℂ`. -/
@[simp, grind =]
theorem mem_pisotConjugates_iff {β : ℝ} {z : ℂ} :
    z ∈ pisotConjugates β ↔ z ∈ (minpoly ℚ β).rootSet ℂ := by
  rw [← Finset.mem_coe, coe_pisotConjugates]

/-- Membership in `pisotConjugates β` is equivalent to membership in `(minpoly ℚ β).aroots ℂ`. -/
theorem mem_pisotConjugates_iff_mem_aroots {β : ℝ} {z : ℂ} :
    z ∈ pisotConjugates β ↔ z ∈ (minpoly ℚ β).aroots ℂ := by
  rw [pisotConjugates_def, Multiset.mem_toFinset]

private lemma nodup_aroots_minpoly_pisot {β : ℝ} (hβ : TauCeti.IsPisot β) :
    ((minpoly ℚ β).aroots ℂ).Nodup := by
  rw [aroots_def]
  exact nodup_roots ((minpoly.irreducible hβ.isIntegral.tower_top).separable.map)

/-- A Pisot number `β` has exactly `pisotDegree β` distinct complex Galois conjugates. -/
theorem card_pisotConjugates {β : ℝ} (hβ : TauCeti.IsPisot β) :
    (pisotConjugates β).card = pisotDegree β := by
  rw [pisotConjugates_def, Multiset.toFinset_card_of_nodup (nodup_aroots_minpoly_pisot hβ),
    IsAlgClosed.card_aroots_eq_natDegree, pisotDegree_def]

/-- For a Pisot number `β`, `(β : ℂ)` belongs to `pisotConjugates β`. -/
theorem ofReal_mem_pisotConjugates {β : ℝ} (hβ : TauCeti.IsPisot β) :
    (β : ℂ) ∈ pisotConjugates β :=
  mem_pisotConjugates_iff.mpr (ofReal_mem_rootSet_minpoly hβ.isIntegral.tower_top.isAlgebraic)

/-- `pisotConjugates β` is invariant under complex conjugation. -/
@[grind =]
theorem star_mem_pisotConjugates_iff {β : ℝ} {z : ℂ} :
    star z ∈ pisotConjugates β ↔ z ∈ pisotConjugates β := by
  simp only [mem_pisotConjugates_iff, Complex.star_def]
  refine ⟨fun h ↦ ?_, starRingEnd_mem_rootSet_minpoly⟩
  simpa using starRingEnd_mem_rootSet_minpoly h

/-- Every complex Galois conjugate `γ ≠ β` of a Pisot number `β` satisfies `‖γ‖ < 1`. -/
theorem norm_lt_one_of_mem_pisotConjugates {β : ℝ} (hβ : TauCeti.IsPisot β) {γ : ℂ}
    (hγ : γ ∈ pisotConjugates β) (hne : γ ≠ (β : ℂ)) :
    ‖γ‖ < 1 :=
  hβ.hasConjugatesLtOne.norm_lt_one (mem_pisotConjugates_iff.mp hγ) hne

/-- Uniform conjugate contraction for a Pisot number `β`: there exists `ρ ∈ [0, 1)` bounding `‖γ‖`
for every Galois conjugate `γ ≠ β`. -/
theorem exists_norm_le_of_mem_pisotConjugates {β : ℝ} (hβ : TauCeti.IsPisot β) :
    ∃ ρ ∈ Set.Ico (0 : ℝ) 1, ∀ γ ∈ pisotConjugates β, γ ≠ (β : ℂ) → ‖γ‖ ≤ ρ := by
  classical
  let s : Finset ℂ := (pisotConjugates β).erase (β : ℂ)
  by_cases hs : s.Nonempty
  · refine ⟨s.sup' hs (fun γ ↦ ‖γ‖), ⟨?_, ?_⟩, fun γ hγ hne ↦ ?_⟩
    · obtain ⟨γ₀, hγ₀⟩ := hs
      exact (norm_nonneg γ₀).trans (Finset.le_sup' (fun γ : ℂ ↦ ‖γ‖) hγ₀)
    · exact (Finset.sup'_lt_iff hs).mpr fun γ hγ ↦
        norm_lt_one_of_mem_pisotConjugates hβ (Finset.mem_of_mem_erase hγ)
          (Finset.ne_of_mem_erase hγ)
    · exact Finset.le_sup' (fun z : ℂ ↦ ‖z‖) (Finset.mem_erase.mpr ⟨hne, hγ⟩)
  · rw [Finset.not_nonempty_iff_eq_empty] at hs
    refine ⟨0, ⟨le_rfl, zero_lt_one⟩, fun γ hγ hne ↦ ?_⟩
    have hmem : γ ∈ s := Finset.mem_erase.mpr ⟨hne, hγ⟩
    rw [hs] at hmem
    exact (Finset.notMem_empty γ hmem).elim

/-- Computable integer Newton power-sum trace of `(minpoly ℤ β)` at exponent `n`. -/
def pisotPowerTrace (β : ℝ) (n : ℕ) : ℤ :=
  (minpoly ℤ β).newtonPowerSum (pisotDegree β) n

/-- Definitional unfolding of `pisotPowerTrace`. -/
theorem pisotPowerTrace_def (β : ℝ) (n : ℕ) :
    pisotPowerTrace β n = (minpoly ℤ β).newtonPowerSum (pisotDegree β) n := by
  rfl

/-- Over `ℂ`, the integer trace `pisotPowerTrace β n` equals the `n`-th power sum over
`pisotConjugates β`. -/
theorem pisotPowerTrace_cast_complex {β : ℝ} (hβ : TauCeti.IsPisot β) (n : ℕ) :
    (pisotPowerTrace β n : ℂ) = ∑ γ ∈ pisotConjugates β, γ ^ n := by
  have hmon : (minpoly ℤ β).Monic := minpoly.monic hβ.isIntegral
  have hdeg : (minpoly ℤ β).natDegree = pisotDegree β :=
    (pisotDegree_eq_natDegree_minpoly_int hβ).symm
  have hsp : ((minpoly ℤ β).map (algebraMap ℤ ℂ)).Splits := IsAlgClosed.splits _
  rw [pisotPowerTrace_def, cast_newtonPowerSum_eq_sum_roots_map hsp hmon hdeg n]
  have hroots : ((minpoly ℤ β).map (algebraMap ℤ ℂ)).roots = (minpoly ℚ β).aroots ℂ := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hβ.isIntegral, aroots_map, aroots_def]
  rw [hroots, pisotConjugates_def, Finset.sum_eq_multiset_sum,
    Multiset.toFinset_val, Multiset.dedup_eq_self.mpr (nodup_aroots_minpoly_pisot hβ)]

/-- For every Pisot number `β` and `n : ℕ`, the `n`-th power sum of its Galois conjugates is an
integer. -/
theorem exists_int_eq_sum_pisotConjugates_pow {β : ℝ} (hβ : TauCeti.IsPisot β) (n : ℕ) :
    ∃ T : ℤ, (T : ℂ) = ∑ γ ∈ pisotConjugates β, γ ^ n :=
  ⟨pisotPowerTrace β n, pisotPowerTrace_cast_complex hβ n⟩

/-- Real trace decomposition `β ^ n + ∑_{γ ≠ β} Re(γ ^ n) = pisotPowerTrace β n`. -/
theorem pow_add_sum_erase_pisotConjugates_re {β : ℝ} (hβ : TauCeti.IsPisot β) (n : ℕ) :
    β ^ n + ∑ γ ∈ (pisotConjugates β).erase (β : ℂ), (γ ^ n).re = (pisotPowerTrace β n : ℝ) := by
  classical
  have hsum := (Finset.add_sum_erase (pisotConjugates β) (fun γ : ℂ ↦ γ ^ n)
    (ofReal_mem_pisotConjugates hβ)).trans (pisotPowerTrace_cast_complex hβ n).symm
  have hre := congrArg Complex.re hsum
  simpa [← Complex.ofReal_pow] using hre

/-- The imaginary part of `∑_{γ ≠ β} γ ^ n` over the non-dominant Galois conjugates vanishes. -/
theorem sum_erase_pisotConjugates_pow_im {β : ℝ} (hβ : TauCeti.IsPisot β) (n : ℕ) :
    (∑ γ ∈ (pisotConjugates β).erase (β : ℂ), γ ^ n).im = 0 := by
  classical
  have hsum := (Finset.add_sum_erase (pisotConjugates β) (fun γ : ℂ ↦ γ ^ n)
    (ofReal_mem_pisotConjugates hβ)).trans (pisotPowerTrace_cast_complex hβ n).symm
  have him := congrArg Complex.im hsum
  simpa [← Complex.ofReal_pow] using him

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ s, f i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have ha0 : Tendsto (f a) atTop (𝓝 0) := hf a (Finset.mem_insert_self a s)
    have hs0 : Tendsto (fun n : ℕ ↦ ∑ i ∈ s, f i n) atTop (𝓝 0) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha] using ha0.add hs0

/-- For a Pisot number `β`, `β ^ n - pisotPowerTrace β n` tends to `0` as `n → ∞`. -/
theorem tendsto_pow_sub_pisotPowerTrace {β : ℝ} (hβ : TauCeti.IsPisot β) :
    Tendsto (fun n : ℕ ↦ β ^ n - (pisotPowerTrace β n : ℝ)) atTop (𝓝 0) := by
  classical
  have heq : (fun n : ℕ ↦ β ^ n - (pisotPowerTrace β n : ℝ)) =
      fun n : ℕ ↦ -∑ γ ∈ (pisotConjugates β).erase (β : ℂ), (γ ^ n).re := by
    ext n
    linarith [pow_add_sum_erase_pisotConjugates_re hβ n]
  rw [heq, show (0 : ℝ) = -(0 : ℝ) by ring]
  refine Tendsto.neg (tendsto_finset_sum_zero _ fun γ hγ ↦ ?_)
  have hlt : ‖γ‖ < 1 :=
    norm_lt_one_of_mem_pisotConjugates hβ (Finset.mem_of_mem_erase hγ) (Finset.ne_of_mem_erase hγ)
  exact (Complex.continuous_re.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hlt)

/-- For a Pisot number `β`, there exists a sequence of integers `T : ℕ → ℤ` such that
`β ^ n - T n → 0` as `n → ∞`. -/
theorem exists_int_tendsto_pow_sub {β : ℝ} (hβ : TauCeti.IsPisot β) :
    ∃ T : ℕ → ℤ, Tendsto (fun n : ℕ ↦ β ^ n - (T n : ℝ)) atTop (𝓝 0) :=
  ⟨pisotPowerTrace β, tendsto_pow_sub_pisotPowerTrace hβ⟩

private lemma coe_intCast_unitAddCircle (k : ℤ) : ((k : ℝ) : UnitAddCircle) = 0 := by
  have hk : (k : ℝ) = k • (1 : ℝ) := by simp
  rw [hk, QuotientAddGroup.mk_zsmul, AddCircle.coe_period, zsmul_zero]

/-- For a Pisot number `β`, the fractional powers `(β ^ n : UnitAddCircle)` converge to `0` in
`ℝ / ℤ` as `n → ∞`. -/
theorem tendsto_coe_pow_unitAddCircle {β : ℝ} (hβ : TauCeti.IsPisot β) :
    Tendsto (fun n : ℕ ↦ ((β ^ n : ℝ) : UnitAddCircle)) atTop (𝓝 0) := by
  have hcont : Tendsto (fun x : ℝ ↦ (x : UnitAddCircle)) (𝓝 0) (𝓝 0) := by
    have h0 := (QuotientAddGroup.continuous_mk (N := AddSubgroup.zmultiples (1 : ℝ))).tendsto 0
    rwa [QuotientAddGroup.mk_zero] at h0
  refine (hcont.comp (tendsto_pow_sub_pisotPowerTrace hβ)).congr fun n ↦ ?_
  change ((β ^ n - (pisotPowerTrace β n : ℝ) : ℝ) : UnitAddCircle) = ((β ^ n : ℝ) : UnitAddCircle)
  rw [QuotientAddGroup.mk_sub, coe_intCast_unitAddCircle, sub_zero]

/-! ### Section 2: Bounded-conjugate finiteness in `ℤ[β]` and `ℚ(β)` -/

/-- For a Pisot number `β`, the intermediate field `ℚ(β)` has underlying `ℚ`-subalgebra `ℚ[β]`. -/
theorem intermediateField_adjoin_toSubalgebra_eq_adjoin {β : ℝ} (hβ : TauCeti.IsPisot β) :
    (IntermediateField.adjoin ℚ ({β} : Set ℝ)).toSubalgebra = Algebra.adjoin ℚ ({β} : Set ℝ) := by
  have hle : Algebra.adjoin ℚ ({β} : Set ℝ) ≤
      (IntermediateField.adjoin ℚ ({β} : Set ℝ)).toSubalgebra := by
    rw [Algebra.adjoin_le_iff]
    intro x hx
    exact IntermediateField.subset_adjoin ℚ ({β} : Set ℝ) hx
  refine le_antisymm ?_ hle
  intro z hz
  have hβ_rat : IsIntegral ℚ β := hβ.isIntegral.tower_top
  let pb := IntermediateField.adjoin.powerBasis hβ_rat
  let z_K : ℚ⟮β⟯ := ⟨z, hz⟩
  have hrepr : z_K = ∑ i : Fin pb.dim, pb.basis.repr z_K i • pb.gen ^ (i : ℕ) := by
    simpa [pb.basis_eq_pow] using (pb.basis.sum_repr z_K).symm
  have hz_eq : z = ∑ i : Fin pb.dim, (pb.basis.repr z_K i : ℝ) * β ^ (i : ℕ) := by
    have hval := congrArg (algebraMap ℚ⟮β⟯ ℝ) hrepr
    simpa [pb, z_K, map_sum, Algebra.smul_def,
      IntermediateField.AdjoinSimple.algebraMap_gen] using hval
  rw [hz_eq]
  refine Subalgebra.sum_mem _ fun i _ ↦ Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) ?_
  exact Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton ℚ β) (i : ℕ)

/-- For a Pisot number `β`, `IntermediateField.adjoin ℚ {β}` and `Algebra.adjoin ℚ {β}` coincide as
subsets of `ℝ`. -/
theorem coe_intermediateField_adjoin_eq_adjoin {β : ℝ} (hβ : TauCeti.IsPisot β) :
    (IntermediateField.adjoin ℚ ({β} : Set ℝ) : Set ℝ) =
      (Algebra.adjoin ℚ ({β} : Set ℝ) : Set ℝ) :=
  congrArg SetLike.coe (intermediateField_adjoin_toSubalgebra_eq_adjoin hβ)

/-- Membership in `IntermediateField.adjoin ℚ {β}` is equivalent to membership in
`Algebra.adjoin ℚ {β}` when `β` is a Pisot number. -/
@[simp, grind =]
theorem mem_intermediateField_adjoin_pisot_iff {β : ℝ} (hβ : TauCeti.IsPisot β) {z : ℝ} :
    z ∈ IntermediateField.adjoin ℚ ({β} : Set ℝ) ↔ z ∈ Algebra.adjoin ℚ ({β} : Set ℝ) := by
  rw [← SetLike.mem_coe, coe_intermediateField_adjoin_eq_adjoin hβ, SetLike.mem_coe]

/-- Clearing denominators from `ℚ[β]` to `ℤ[β]`: every `z ∈ Algebra.adjoin ℚ {β}` has a positive
natural multiple `(N : ℝ) * z ∈ Algebra.adjoin ℤ {β}`. -/
theorem exists_pos_nat_mul_mem_adjoin_int {β z : ℝ} (hz : z ∈ Algebra.adjoin ℚ ({β} : Set ℝ)) :
    ∃ N : ℕ, 0 < N ∧ (N : ℝ) * z ∈ Algebra.adjoin ℤ ({β} : Set ℝ) := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hz
  obtain ⟨P, hP⟩ := hz
  have hP' : z = aeval β P := hP.symm
  let N : ℕ := ∏ k ∈ P.support, (P.coeff k).den
  have hN_pos : 0 < N := Finset.prod_pos fun k _ ↦ (P.coeff k).den_pos
  refine ⟨N, hN_pos, ?_⟩
  rw [hP', P.as_sum_support_C_mul_X_pow, map_sum, Finset.mul_sum]
  refine Subalgebra.sum_mem _ fun k hk ↦ ?_
  have hdvd : (P.coeff k).den ∣ N := Finset.dvd_prod_of_mem (fun j ↦ (P.coeff j).den) hk
  obtain ⟨q, hq⟩ := hdvd
  have hnum : (N : ℚ) * P.coeff k = ((q : ℤ) * (P.coeff k).num : ℤ) := by
    have hden_ne : ((P.coeff k).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (P.coeff k).den_pos.ne'
    apply mul_right_cancel₀ hden_ne
    calc (N : ℚ) * P.coeff k * (P.coeff k).den
        = (N : ℚ) * (P.coeff k * (P.coeff k).den) := by ring
      _ = (N : ℚ) * (P.coeff k).num := by rw [Rat.mul_den_eq_num]
      _ = (((q : ℤ) * (P.coeff k).num : ℤ) : ℚ) * (P.coeff k).den := by
          rw [hq]; push_cast; ring
  have hterm : (N : ℝ) * aeval β (C (P.coeff k) * X ^ k) =
      (((q : ℤ) * (P.coeff k).num : ℤ) : ℝ) * β ^ k := by
    simp only [map_mul, aeval_C, eq_ratCast, aeval_X_pow]
    rw [← mul_assoc]
    exact congrArg (· * β ^ k) (by exact_mod_cast hnum)
  rw [hterm]
  have hβ_mem : β ∈ Algebra.adjoin ℤ ({β} : Set ℝ) := Algebra.self_mem_adjoin_singleton ℤ β
  simpa [zsmul_eq_mul] using
    Subalgebra.zsmul_mem _ (Subalgebra.pow_mem _ hβ_mem k) ((q : ℤ) * (P.coeff k).num)

/-- Clearing denominators from `ℚ(β)` to `ℤ[β]` for a Pisot number `β`. -/
theorem exists_pos_nat_mul_mem_adjoin_int_of_mem_intermediateField {β z : ℝ}
    (hβ : TauCeti.IsPisot β) (hz : z ∈ IntermediateField.adjoin ℚ ({β} : Set ℝ)) :
    ∃ N : ℕ, 0 < N ∧ (N : ℝ) * z ∈ Algebra.adjoin ℤ ({β} : Set ℝ) :=
  exists_pos_nat_mul_mem_adjoin_int ((mem_intermediateField_adjoin_pisot_iff hβ).mp hz)

/-- Every element of `ℤ[β]` is an algebraic integer when `β` is a Pisot number. -/
theorem isIntegral_of_mem_adjoin_int_pisot {β z : ℝ} (hβ : TauCeti.IsPisot β)
    (hz : z ∈ Algebra.adjoin ℤ ({β} : Set ℝ)) :
    IsIntegral ℤ z := by
  have hle : Algebra.adjoin ℤ ({β} : Set ℝ) ≤ integralClosure ℤ ℝ :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr hβ.isIntegral)
  exact hle hz

private lemma geom_sum_le_inv_one_sub {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (m : ℕ) :
    ∑ k ∈ Finset.range m, ρ ^ k ≤ (1 - ρ)⁻¹ := by
  have h1 : (∑ k ∈ Finset.range m, ρ ^ k) * (1 - ρ) = 1 - ρ ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
      ring
  have hpos : 0 < 1 - ρ := sub_pos.mpr hρ1
  rw [← one_div, le_div_iff₀ hpos, h1]
  linarith [pow_nonneg hρ0 m]

/-- Bounded-conjugate finiteness in `ℤ[β]`: for a Pisot number `β`, any `x₀ ∈ ℤ[β]`, and bounds
`B, M : ℝ`, the set of all `z : ℝ` with `|z| ≤ B` representable as
`β ^ n * x₀ - ∑ k ∈ Finset.range m, c k * β ^ k` with `|c k| ≤ M` is finite. -/
theorem finite_pisot_bounded_orbit {β : ℝ} (hβ : TauCeti.IsPisot β) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Algebra.adjoin ℤ ({β} : Set ℝ)) (B M : ℝ) :
    {z : ℝ | |z| ≤ B ∧ ∃ (n m : ℕ) (c : ℕ → ℤ),
      (∀ k < m, |(c k : ℝ)| ≤ M) ∧
      z = β ^ n * x₀ - ∑ k ∈ Finset.range m, (c k : ℝ) * β ^ k}.Finite := by
  obtain ⟨ρ, ⟨hρ0, hρ1⟩, hρ_bound⟩ := exists_norm_le_of_mem_pisotConjugates hβ
  have hx₀_range := hx₀
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx₀_range
  obtain ⟨P₀, hP₀⟩ := hx₀_range
  have hP₀' : aeval β P₀ = x₀ := hP₀
  let B' : ℝ := max B 0
  let M' : ℝ := max M 0
  have hB' : 0 ≤ B' := le_max_right B 0
  have hM' : 0 ≤ M' := le_max_right M 0
  let C : ℝ := max B' (TauCeti.house x₀ + M' * (1 - ρ)⁻¹)
  have hC : 0 ≤ C := hB'.trans (le_max_left _ _)
  let K : IntermediateField ℚ ℝ := ℚ⟮β⟯
  have : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hβ.isIntegral.tower_top
  let _ : NumberField K := ⟨⟩
  let β_K : K := IntermediateField.AdjoinSimple.gen ℚ β
  have hβ_K_coe : algebraMap K ℝ β_K = β := IntermediateField.AdjoinSimple.algebraMap_gen ℚ β
  let x₀_K : K := aeval β_K P₀
  have hx₀_K_coe : algebraMap K ℝ x₀_K = x₀ := by
    rw [← hP₀']
    simpa [x₀_K, ← hβ_K_coe] using (aeval_algebraMap_apply ℝ β_K P₀).symm
  refine (TauCeti.finite_setOf_isIntegral_house_le (F := ℝ) (pisotDegree β) C).1.subset ?_
  rintro z ⟨hzB, n, m, c, hc, rfl⟩
  have hz_mem : β ^ n * x₀ - ∑ k ∈ Finset.range m, (c k : ℝ) * β ^ k ∈
      Algebra.adjoin ℤ ({β} : Set ℝ) := by
    refine Subalgebra.sub_mem _ (Subalgebra.mul_mem _ ?_ hx₀) (Subalgebra.sum_mem _ fun k _ ↦ ?_)
    · exact Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton ℤ β) n
    · simpa [zsmul_eq_mul] using Subalgebra.zsmul_mem _
        (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton ℤ β) k) (c k)
  let z_K : K := β_K ^ n * x₀_K - ∑ k ∈ Finset.range m, (c k : K) * β_K ^ k
  have hz_K_coe : algebraMap K ℝ z_K =
      β ^ n * x₀ - ∑ k ∈ Finset.range m, (c k : ℝ) * β ^ k := by
    simp [z_K, map_sub, map_mul, map_pow, map_sum, hβ_K_coe, hx₀_K_coe]
  have hmin_z : minpoly ℚ (β ^ n * x₀ - ∑ k ∈ Finset.range m, (c k : ℝ) * β ^ k) =
      minpoly ℚ z_K := by
    rw [← hz_K_coe]
    exact minpoly.algHom_eq (IsScalarTower.toAlgHom ℚ K ℝ) (algebraMap K ℝ).injective z_K
  refine ⟨isIntegral_of_mem_adjoin_int_pisot hβ hz_mem, ?_, ?_⟩
  · rw [hmin_z, pisotDegree_def]
    exact (minpoly.natDegree_le z_K).trans_eq
      (IntermediateField.adjoin.finrank hβ.isIntegral.tower_top)
  · rw [← hz_K_coe, TauCeti.house_map, TauCeti.house_le_iff hC]
    intro w hw
    rw [← NumberField.Embeddings.range_eval_eq_rootSet_minpoly K ℂ z_K] at hw
    obtain ⟨φ, rfl⟩ := hw
    have hγ_mem : φ β_K ∈ pisotConjugates β := by
      rw [mem_pisotConjugates_iff, ← IntermediateField.minpoly_gen ℚ β,
        ← NumberField.Embeddings.range_eval_eq_rootSet_minpoly K ℂ β_K]
      exact ⟨φ, rfl⟩
    by_cases hγ_eq : φ β_K = (β : ℂ)
    · have hφ_x₀ : φ x₀_K = (x₀ : ℂ) := by
        calc φ (aeval β_K P₀)
            = aeval (φ β_K) P₀ := by simpa using (aeval_algHom_apply φ.toIntAlgHom β_K P₀).symm
          _ = aeval (β : ℂ) P₀ := by rw [hγ_eq]
          _ = (x₀ : ℂ) := by
              rw [← hP₀']
              simpa using (aeval_algebraMap_apply ℂ β P₀)
      have hφ_z : φ z_K = ((β ^ n * x₀ - ∑ k ∈ Finset.range m, (c k : ℝ) * β ^ k : ℝ) : ℂ) := by
        simp [z_K, map_sub, map_mul, map_pow, map_sum, hγ_eq, hφ_x₀]
      dsimp only
      rw [hφ_z, Complex.norm_real, Real.norm_eq_abs]
      exact (hzB.trans (le_max_left B 0)).trans (le_max_left _ _)
    · have hγ_le : ‖φ β_K‖ ≤ ρ := hρ_bound (φ β_K) hγ_mem hγ_eq
      have hφ_x₀_le : ‖φ x₀_K‖ ≤ TauCeti.house x₀ := by
        rw [← hx₀_K_coe, TauCeti.house_map]
        refine TauCeti.norm_le_house_of_mem_rootSet ?_
        rw [← NumberField.Embeddings.range_eval_eq_rootSet_minpoly K ℂ x₀_K]
        exact ⟨φ, rfl⟩
      have hterm1 : ‖(φ β_K) ^ n * φ x₀_K‖ ≤ TauCeti.house x₀ := by
        rw [norm_mul, norm_pow]
        have hpow1 : ‖φ β_K‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg _) (hγ_le.trans hρ1.le)
        calc ‖φ β_K‖ ^ n * ‖φ x₀_K‖
            ≤ 1 * TauCeti.house x₀ :=
              mul_le_mul hpow1 hφ_x₀_le (norm_nonneg _) zero_le_one
          _ = TauCeti.house x₀ := one_mul _
      have hterm2 : ‖∑ k ∈ Finset.range m, (c k : ℂ) * (φ β_K) ^ k‖ ≤ M' * (1 - ρ)⁻¹ := by
        calc ‖∑ k ∈ Finset.range m, (c k : ℂ) * (φ β_K) ^ k‖
            ≤ ∑ k ∈ Finset.range m, ‖(c k : ℂ) * (φ β_K) ^ k‖ := norm_sum_le _ _
          _ ≤ ∑ k ∈ Finset.range m, M' * ρ ^ k := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              rw [norm_mul, norm_pow, Complex.norm_intCast]
              exact mul_le_mul ((hc k (Finset.mem_range.mp hk)).trans (le_max_left M 0))
                (pow_le_pow_left₀ (norm_nonneg _) hγ_le k)
                (pow_nonneg (norm_nonneg _) k) hM'
          _ = M' * ∑ k ∈ Finset.range m, ρ ^ k := (Finset.mul_sum _ _ _).symm
          _ ≤ M' * (1 - ρ)⁻¹ :=
              mul_le_mul_of_nonneg_left (geom_sum_le_inv_one_sub hρ0 hρ1 m) hM'
      have hφ_sub : φ z_K =
          (φ β_K) ^ n * φ x₀_K - ∑ k ∈ Finset.range m, (c k : ℂ) * (φ β_K) ^ k := by
        simp [z_K, map_sub, map_mul, map_pow, map_sum]
      dsimp only
      rw [hφ_sub]
      exact ((norm_sub_le _ _).trans (add_le_add hterm1 hterm2)).trans (le_max_right _ _)

/-- Bounded-conjugate finiteness in `ℚ[β]`: for a Pisot number `β`, any `x ∈ ℚ[β]`, and bounds
`B, M : ℝ`, the set of all `y : ℝ` with `|y| ≤ B` representable as
`β ^ n * x - ∑ k ∈ Finset.range m, c k * β ^ k` with `|c k| ≤ M` is finite. -/
theorem finite_pisot_rat_bounded_orbit {β : ℝ} (hβ : TauCeti.IsPisot β) {x : ℝ}
    (hx : x ∈ Algebra.adjoin ℚ ({β} : Set ℝ)) (B M : ℝ) :
    {y : ℝ | |y| ≤ B ∧ ∃ (n m : ℕ) (c : ℕ → ℤ),
      (∀ k < m, |(c k : ℝ)| ≤ M) ∧
      y = β ^ n * x - ∑ k ∈ Finset.range m, (c k : ℝ) * β ^ k}.Finite := by
  obtain ⟨N, hN_pos, hNx⟩ := exists_pos_nat_mul_mem_adjoin_int hx
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  have hinj : Function.Injective (fun y : ℝ ↦ (N : ℝ) * y) := mul_right_injective₀ hN_ne
  refine Set.Finite.of_finite_image ?_ hinj.injOn
  refine (finite_pisot_bounded_orbit hβ hNx ((N : ℝ) * max B 0) ((N : ℝ) * max M 0)).subset ?_
  rintro _ ⟨y, ⟨hyB, n, m, c, hc, rfl⟩, rfl⟩
  refine ⟨?_, n, m, fun k ↦ (N : ℤ) * c k, fun k hk ↦ ?_, ?_⟩
  · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]
    exact mul_le_mul_of_nonneg_left (hyB.trans (le_max_left B 0)) (Nat.cast_nonneg N)
  · push_cast
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]
    exact mul_le_mul_of_nonneg_left ((hc k hk).trans (le_max_left M 0)) (Nat.cast_nonneg N)
  · dsimp only
    rw [mul_sub, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      push_cast; ring

/-! ### Section 3: Torus Fourier uniqueness and Euclidean absolute-continuity pullback -/

/-- The canonical quotient additive group homomorphism `(Fin r → ℝ) →+ UnitAddTorus (Fin r)`
reducing each coordinate modulo `1`. -/
def torusQuot (r : ℕ) : (Fin r → ℝ) →+ UnitAddTorus (Fin r) where
  toFun v i := (v i : UnitAddCircle)
  map_zero' := by ext i; simp
  map_add' u v := by ext i; simp [QuotientAddGroup.mk_add]

/-- Definitional unfolding of `torusQuot` as a function. -/
theorem torusQuot_def (r : ℕ) :
    (torusQuot r : (Fin r → ℝ) → UnitAddTorus (Fin r)) = fun v i ↦ (v i : UnitAddCircle) := by
  rfl

/-- Coordinatewise evaluation of `torusQuot`. -/
@[simp, grind =]
theorem torusQuot_apply (r : ℕ) (v : Fin r → ℝ) (i : Fin r) :
    torusQuot r v i = (v i : UnitAddCircle) := by
  rfl

/-- `torusQuot r` is continuous. -/
theorem continuous_torusQuot (r : ℕ) : Continuous (torusQuot r) :=
  continuous_pi fun i ↦ (AddCircle.continuous_mk' 1).comp (continuous_apply i)

/-- `torusQuot r` is measurable. -/
theorem measurable_torusQuot (r : ℕ) : Measurable (torusQuot r) :=
  (continuous_torusQuot r).measurable

/-- Integer vectors lie in the kernel of `torusQuot r`. -/
theorem torusQuot_intCast (r : ℕ) (k : Fin r → ℤ) :
    torusQuot r (fun i ↦ (k i : ℝ)) = 0 := by
  ext i
  exact coe_intCast_unitAddCircle (k i)

/-- `torusQuot r` is invariant under translation by integer vectors. -/
theorem torusQuot_add_intCast (r : ℕ) (v : Fin r → ℝ) (k : Fin r → ℤ) :
    torusQuot r (v + fun i ↦ (k i : ℝ)) = torusQuot r v := by
  rw [map_add, torusQuot_intCast, add_zero]

/-- Evaluating `UnitAddTorus.mFourier m` on `torusQuot r v` produces
`exp (2 * π * i * ∑ j, m j * v j)`. -/
theorem mFourier_torusQuot (r : ℕ) (m : Fin r → ℤ) (v : Fin r → ℝ) :
    UnitAddTorus.mFourier m (torusQuot r v) =
      Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin r, ((m j : ℝ) * v j : ℂ)) := by
  rw [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [torusQuot_apply, fourier_coe_apply, Complex.ofReal_one, div_one]
  congr 1
  push_cast
  ring

/-- The `m`-th Fourier coefficient `∫ u, mFourier (-m) u ∂ψ` of a measure `ψ` on
`UnitAddTorus (Fin r)`. -/
def torusFourierCoeff {r : ℕ} (ψ : Measure (UnitAddTorus (Fin r))) (m : Fin r → ℤ) : ℂ :=
  ∫ u, UnitAddTorus.mFourier (-m) u ∂ψ

/-- Definitional unfolding of `torusFourierCoeff`. -/
theorem torusFourierCoeff_def {r : ℕ} (ψ : Measure (UnitAddTorus (Fin r))) (m : Fin r → ℤ) :
    torusFourierCoeff ψ m = ∫ u, UnitAddTorus.mFourier (-m) u ∂ψ := by
  rfl

/-- At frequency `0`, the Fourier coefficient of any probability measure on `UnitAddTorus (Fin r)`
equals `1`. -/
@[simp, grind =]
theorem torusFourierCoeff_zero {r : ℕ} (ψ : Measure (UnitAddTorus (Fin r)))
    [IsProbabilityMeasure ψ] :
    torusFourierCoeff ψ 0 = 1 := by
  rw [torusFourierCoeff_def, neg_zero, UnitAddTorus.mFourier_zero]
  simp

/-- The Fourier coefficients of Haar probability measure `volume` on `UnitAddTorus (Fin r)` vanish
at every nonzero frequency and equal `1` at `0`. -/
theorem torusFourierCoeff_volume {r : ℕ} (m : Fin r → ℤ) :
    torusFourierCoeff (volume : Measure (UnitAddTorus (Fin r))) m = if m = 0 then 1 else 0 := by
  split_ifs with hm
  · subst hm
    exact torusFourierCoeff_zero volume
  · rw [torusFourierCoeff_def, UnitAddTorus.mFourier]
    simp only [ContinuousMap.coe_mk]
    rw [MeasureTheory.integral_fintype_prod_volume_eq_prod]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hm
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have hvol : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
      simp [AddCircle.volume_eq_smul_haarAddCircle]
    rw [hvol]
    have hne : -m i ≠ 0 := neg_ne_zero.mpr hi
    have hcoeff := congrFun (fourierCoeff_fourier (T := (1 : ℝ)) (-m i)) 0
    simpa [fourierCoeff, fourier_zero, Pi.single_apply, hne] using hcoeff

/-- Weak convergence of probability measures on `UnitAddTorus (Fin r)` is equivalent to pointwise
convergence of all integer Fourier coefficients `torusFourierCoeff`. -/
theorem tendsto_iff_forall_torusFourierCoeff_tendsto {r : ℕ} {ι : Type*} {L : Filter ι}
    {ψs : ι → ProbabilityMeasure (UnitAddTorus (Fin r))}
    {ψ : ProbabilityMeasure (UnitAddTorus (Fin r))} :
    Tendsto ψs L (𝓝 ψ) ↔
      ∀ m : Fin r → ℤ,
        Tendsto (fun k ↦ torusFourierCoeff (ψs k : Measure (UnitAddTorus (Fin r))) m) L
          (𝓝 (torusFourierCoeff (ψ : Measure (UnitAddTorus (Fin r))) m)) := by
  constructor
  · intro h m
    exact (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1 h
      (BoundedContinuousFunction.mkOfCompact (UnitAddTorus.mFourier (-m)))
  · intro h
    have hint (f : C(UnitAddTorus (Fin r), ℂ)) (ρ : ProbabilityMeasure (UnitAddTorus (Fin r))) :
        Integrable (fun u ↦ f u) (ρ : Measure (UnitAddTorus (Fin r))) :=
      Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
        (ae_of_all _ f.norm_coe_le_norm)
    have hLip (ρ : ProbabilityMeasure (UnitAddTorus (Fin r))) :
        LipschitzWith 1 (fun f : C(UnitAddTorus (Fin r), ℂ) ↦
          ∫ u, f u ∂(ρ : Measure (UnitAddTorus (Fin r)))) := by
      apply LipschitzWith.of_dist_le_mul
      intro f g
      rw [dist_eq_norm, ← integral_sub (hint f ρ) (hint g ρ)]
      simpa only [NNReal.coe_one, one_mul, dist_eq_norm, probReal_univ, mul_one,
        ContinuousMap.sub_apply] using
        norm_integral_le_of_norm_le_const (μ := (ρ : Measure (UnitAddTorus (Fin r))))
          (ae_of_all _ fun u ↦ (f - g).norm_coe_le_norm u)
    let S : Submodule ℂ C(UnitAddTorus (Fin r), ℂ) :=
      { carrier := {f | Tendsto
          (fun k ↦ ∫ u, f u ∂(ψs k : Measure (UnitAddTorus (Fin r)))) L
          (𝓝 (∫ u, f u ∂(ψ : Measure (UnitAddTorus (Fin r)))))}
        zero_mem' := by simpa using (tendsto_const_nhds : Tendsto (fun _ : ι ↦ (0 : ℂ)) L (𝓝 0))
        add_mem' := by
          intro f g hf hg
          simpa only [Set.mem_ofPred_eq, ContinuousMap.coe_add, Pi.add_apply,
            integral_add (hint f _) (hint g _)] using hf.add hg
        smul_mem' := by
          intro c f hf
          simpa only [Set.mem_ofPred_eq, ContinuousMap.coe_smul, Pi.smul_apply,
            integral_smul] using hf.const_smul c }
    have hclosed : IsClosed (S : Set C(UnitAddTorus (Fin r), ℂ)) :=
      (LipschitzWith.uniformEquicontinuous _ 1 (fun k ↦ hLip (ψs k))).equicontinuous
        |>.isClosed_setOfPred_tendsto (hLip ψ).continuous
    have hspan : Submodule.span ℂ (range (UnitAddTorus.mFourier (d := Fin r))) ≤ S := by
      apply Submodule.span_le.mpr
      rintro _ ⟨m, rfl⟩
      simpa [S, torusFourierCoeff_def] using h (-m)
    have htop :=
      (Submodule.span ℂ (range (UnitAddTorus.mFourier (d := Fin r)))).topologicalClosure_minimal
        hspan hclosed
    rw [UnitAddTorus.span_mFourier_closure_eq_top] at htop
    apply (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).2
    intro f
    exact htop (Submodule.mem_top :
      f.toContinuousMap ∈ (⊤ : Submodule ℂ C(UnitAddTorus (Fin r), ℂ)))

/-- Two `ProbabilityMeasure`s on `UnitAddTorus (Fin r)` with identical Fourier coefficients are
equal. -/
theorem probabilityMeasure_ext_of_forall_torusFourierCoeff_eq {r : ℕ}
    {ψ₁ ψ₂ : ProbabilityMeasure (UnitAddTorus (Fin r))}
    (h : ∀ m : Fin r → ℤ,
      torusFourierCoeff (ψ₁ : Measure (UnitAddTorus (Fin r))) m =
        torusFourierCoeff (ψ₂ : Measure (UnitAddTorus (Fin r))) m) :
    ψ₁ = ψ₂ := by
  have hlim : Tendsto (fun _ : ℕ ↦ ψ₁) atTop (𝓝 ψ₂) :=
    tendsto_iff_forall_torusFourierCoeff_tendsto.2 fun m ↦ by
      simpa only [h m] using tendsto_const_nhds
  exact tendsto_nhds_unique tendsto_const_nhds hlim

/-- A Borel probability measure on `UnitAddTorus (Fin r)` is uniquely determined by its Fourier
coefficients `torusFourierCoeff`. -/
theorem ext_of_forall_torusFourierCoeff_eq {r : ℕ}
    {ψ₁ ψ₂ : Measure (UnitAddTorus (Fin r))} [IsProbabilityMeasure ψ₁] [IsProbabilityMeasure ψ₂]
    (h : ∀ m : Fin r → ℤ, torusFourierCoeff ψ₁ m = torusFourierCoeff ψ₂ m) :
    ψ₁ = ψ₂ :=
  congrArg ProbabilityMeasure.toMeasure
    (probabilityMeasure_ext_of_forall_torusFourierCoeff_eq
      (ψ₁ := ⟨ψ₁, inferInstance⟩) (ψ₂ := ⟨ψ₂, inferInstance⟩) h)

/-- A probability measure `ψ` on `UnitAddTorus (Fin r)` equals Haar probability measure `volume` if
and only if `torusFourierCoeff ψ m = 0` for every nonzero `m : Fin r → ℤ`. -/
theorem eq_volume_iff_forall_torusFourierCoeff_eq_zero {r : ℕ}
    (ψ : Measure (UnitAddTorus (Fin r))) [IsProbabilityMeasure ψ] :
    ψ = (volume : Measure (UnitAddTorus (Fin r))) ↔
      ∀ m : Fin r → ℤ, m ≠ 0 → torusFourierCoeff ψ m = 0 := by
  refine ⟨?_, fun h ↦ ext_of_forall_torusFourierCoeff_eq fun m ↦ ?_⟩
  · rintro rfl m hm
    rw [torusFourierCoeff_volume, ite_eq_right hm]
  · by_cases hm : m = 0
    · subst hm
      rw [torusFourierCoeff_zero, torusFourierCoeff_volume, ite_eq_left rfl]
    · rw [h m hm, torusFourierCoeff_volume, ite_eq_right hm]

/-- If a Borel measure `η` on `Fin r → ℝ` projects under `torusQuot r` to Haar measure `volume` on
`UnitAddTorus (Fin r)`, then `η` is absolutely continuous with respect to Lebesgue measure on
`Fin r → ℝ`. -/
theorem absolutelyContinuous_of_map_torusQuot_eq_volume {r : ℕ} {η : Measure (Fin r → ℝ)}
    (h : η.map (torusQuot r) = volume) :
    η ≪ (volume : Measure (Fin r → ℝ)) := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hvol ↦ ?_
  let S : Set (Fin r → ℝ) := ⋃ k : Fin r → ℤ, (fun v ↦ v + fun i ↦ (k i : ℝ)) ⁻¹' s
  have hS_meas : MeasurableSet S :=
    MeasurableSet.iUnion fun k ↦ hs.preimage (measurable_id.add measurable_const)
  have hS_null : (volume : Measure (Fin r → ℝ)) S = 0 := by
    rw [measure_iUnion_null_iff]
    intro k
    simpa only [measure_preimage_add_right] using hvol
  let a : Fin r → ℝ := 0
  let Q : Set (Fin r → ℝ) := {x : Fin r → ℝ | ∀ i, x i ∈ Set.Ioc (a i) (a i + 1)}
  have hQ_meas : MeasurableSet Q := MeasurableSet.univ_pi' fun _ ↦ measurableSet_Ioc
  let e := UnitAddTorus.measurableEquivPiIoc a
  let U : Set Q := Subtype.val ⁻¹' S
  have hU_meas : MeasurableSet U := hS_meas.preimage measurable_subtype_coe
  let T : Set (UnitAddTorus (Fin r)) := e ⁻¹' U
  have hT_meas : MeasurableSet T := hU_meas.preimage e.measurable
  have hT_vol : (volume : Measure (UnitAddTorus (Fin r))) T = 0 := by
    have hmp := (UnitAddTorus.measurePreserving_equivPiIoc a).measure_preimage
      hU_meas.nullMeasurableSet
    have hvol_eq : (volume : Measure (UnitAddTorus (Fin r))) =
        Measure.pi fun _ : Fin r ↦ AddCircle.haarAddCircle :=
      TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle
    rw [hvol_eq]
    have hT_eq : (Measure.pi fun _ : Fin r ↦ AddCircle.haarAddCircle) T =
        (Measure.comap Subtype.val volume) U := hmp
    rw [hT_eq, Measure.comap_apply Subtype.val Subtype.val_injective
      (fun _ ht ↦ hQ_meas.subtype_image ht) volume hU_meas]
    exact measure_mono_null (Set.image_preimage_subset Subtype.val S) hS_null
  have hs_sub : s ⊆ torusQuot r ⁻¹' T := by
    intro v hv
    change e (torusQuot r v) ∈ U
    change (e (torusQuot r v)).1 ∈ S
    have hquot : torusQuot r (e (torusQuot r v)).1 = torusQuot r v := by
      have hsymm := e.symm_apply_apply (torusQuot r v)
      rwa [UnitAddTorus.coe_symm_measurableEquivPiIoc_apply] at hsymm
    have hex : ∀ i : Fin r, ∃ k : ℤ, (e (torusQuot r v)).1 i + (k : ℝ) = v i := by
      intro i
      have hi : ((v i - (e (torusQuot r v)).1 i : ℝ) : UnitAddCircle) = 0 := by
        rw [QuotientAddGroup.mk_sub, ← torusQuot_apply, ← torusQuot_apply, hquot, sub_self]
      rw [AddCircle.coe_eq_zero_iff] at hi
      obtain ⟨k, hk⟩ := hi
      exact ⟨k, by linarith [show k • (1 : ℝ) = (k : ℝ) by simp]⟩
    choose k hk using hex
    refine Set.mem_iUnion.mpr ⟨k, ?_⟩
    change (fun i ↦ (e (torusQuot r v)).1 i + (k i : ℝ)) ∈ s
    simpa only [hk] using hv
  have hpre_zero : η (torusQuot r ⁻¹' T) = 0 := by
    rw [← Measure.map_apply (measurable_torusQuot r) hT_meas, h, hT_vol]
  exact measure_mono_null hs_sub hpre_zero

/-- Pushing forward an absolutely continuous measure on `Fin r → ℝ` along any coordinate evaluation
`v ↦ v i` preserves absolute continuity with respect to Lebesgue measure on `ℝ`. -/
theorem absolutelyContinuous_map_eval {r : ℕ} {η : Measure (Fin r → ℝ)}
    (hη : η ≪ (volume : Measure (Fin r → ℝ))) (i : Fin r) :
    η.map (fun v ↦ v i) ≪ (volume : Measure ℝ) := by
  classical
  refine Measure.AbsolutelyContinuous.mk fun s hs hvol ↦ ?_
  rw [Measure.map_apply (measurable_pi_apply i) hs]
  refine hη ?_
  let t : Fin r → Set ℝ := fun j ↦ if j = i then s else Set.univ
  have hpre : (fun v : Fin r → ℝ ↦ v i) ⁻¹' s = Set.univ.pi t := by
    ext v
    simp only [Set.mem_preimage, Set.mem_univ_pi, t]
    refine ⟨fun hv j ↦ ?_, fun hv ↦ by simpa using hv i⟩
    split_ifs with hji
    · subst hji; exact hv
    · exact Set.mem_univ _
  rw [hpre, MeasureTheory.volume_pi, Measure.pi_pi]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp [t, hvol]

/-! ### Section 4: Galois-conjugate Minkowski subspace and Vandermonde isomorphism -/

/-- The Minkowski `ℝ`-subspace of `↥(pisotConjugates β) → ℂ` consisting of conjugation-equivariant
vectors `w(conj γ) = conj (w γ)`. -/
def pisotConjugateSubspace (β : ℝ) : Submodule ℝ (↥(pisotConjugates β) → ℂ) where
  carrier := {w | ∀ γ : ↥(pisotConjugates β),
    w ⟨star γ.1, star_mem_pisotConjugates_iff.mpr γ.2⟩ = star (w γ)}
  zero_mem' γ := by simp
  add_mem' {u v} hu hv γ := by rw [Pi.add_apply, Pi.add_apply, hu γ, hv γ, star_add]
  smul_mem' c {u} hu γ := by
    rw [Pi.smul_apply, Pi.smul_apply, hu γ, star_smul]
    exact congrArg (· • star (u γ)) (star_trivial c).symm

/-- Definitional unfolding of the carrier of `pisotConjugateSubspace`. -/
theorem pisotConjugateSubspace_def (β : ℝ) :
    (pisotConjugateSubspace β : Set (↥(pisotConjugates β) → ℂ)) =
      {w | ∀ γ : ↥(pisotConjugates β),
        w ⟨star γ.1, star_mem_pisotConjugates_iff.mpr γ.2⟩ = star (w γ)} := by
  rfl

/-- Membership characterization for `pisotConjugateSubspace β`. -/
@[simp, grind =]
theorem mem_pisotConjugateSubspace_iff {β : ℝ} {w : ↥(pisotConjugates β) → ℂ} :
    w ∈ pisotConjugateSubspace β ↔
      ∀ γ : ↥(pisotConjugates β),
        w ⟨star γ.1, star_mem_pisotConjugates_iff.mpr γ.2⟩ = star (w γ) := by
  rfl

private def pisotConjPerm (β : ℝ) : ↥(pisotConjugates β) ≃ ↥(pisotConjugates β) where
  toFun γ := ⟨star γ.1, star_mem_pisotConjugates_iff.mpr γ.2⟩
  invFun γ := ⟨star γ.1, star_mem_pisotConjugates_iff.mpr γ.2⟩
  left_inv γ := Subtype.ext (star_star γ.1)
  right_inv γ := Subtype.ext (star_star γ.1)

private lemma pisotConjPerm_apply_apply (β : ℝ) (γ : ↥(pisotConjugates β)) :
    pisotConjPerm β (pisotConjPerm β γ) = γ :=
  Subtype.ext (star_star γ.1)

/-- For every `w : pisotConjugateSubspace β` and `n : ℕ`, the weighted power sum
`∑ γ, γ ^ n * w γ` has zero imaginary part. -/
theorem sum_pisotConjugates_pow_mul_im (β : ℝ) (w : pisotConjugateSubspace β) (n : ℕ) :
    (∑ γ : ↥(pisotConjugates β), γ.1 ^ n * w.1 γ).im = 0 := by
  have hconj : star (∑ γ : ↥(pisotConjugates β), γ.1 ^ n * w.1 γ) =
      ∑ γ : ↥(pisotConjugates β), γ.1 ^ n * w.1 γ := by
    rw [Complex.star_def, map_sum]
    have hstep : ∑ γ : ↥(pisotConjugates β), (starRingEnd ℂ) (γ.1 ^ n * w.1 γ) =
        ∑ γ : ↥(pisotConjugates β), (pisotConjPerm β γ).1 ^ n * w.1 (pisotConjPerm β γ) := by
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [← Complex.star_def, star_mul', star_pow, ← w.2 γ]
      rfl
    rw [hstep]
    exact (pisotConjPerm β).sum_comp (fun γ ↦ γ.1 ^ n * w.1 γ)
  exact Complex.conj_eq_iff_im.mp hconj

/-- The Vandermonde `ℝ`-linear map `pisotConjugateSubspace β →ₗ[ℝ] (Fin (pisotDegree β) → ℝ)`
sending `w` to `fun m ↦ (∑ γ, γ ^ m * w γ).re`. -/
def pisotRho (β : ℝ) : pisotConjugateSubspace β →ₗ[ℝ] (Fin (pisotDegree β) → ℝ) where
  toFun w m := (∑ γ : ↥(pisotConjugates β), γ.1 ^ (m : ℕ) * w.1 γ).re
  map_add' u v := by
    ext m
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c u := by
    ext m
    have hsmul : ∑ γ : ↥(pisotConjugates β), γ.1 ^ (m : ℕ) * (c • u).1 γ =
        c • ∑ γ : ↥(pisotConjugates β), γ.1 ^ (m : ℕ) * u.1 γ := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [Submodule.coe_smul_of_tower, Pi.smul_apply, mul_smul_comm]
    rw [hsmul, Complex.smul_re, RingHom.id_apply, Pi.smul_apply]

/-- Definitional unfolding of `pisotRho`. -/
theorem pisotRho_def (β : ℝ) :
    (pisotRho β : pisotConjugateSubspace β → (Fin (pisotDegree β) → ℝ)) =
      fun (w : pisotConjugateSubspace β) (m : Fin (pisotDegree β)) ↦
        (∑ γ : ↥(pisotConjugates β), γ.1 ^ (m : ℕ) * w.1 γ).re := by
  rfl

/-- Coordinatewise evaluation of `pisotRho`. -/
@[simp, grind =]
theorem pisotRho_apply (β : ℝ) (w : pisotConjugateSubspace β) (m : Fin (pisotDegree β)) :
    pisotRho β w m = (∑ γ : ↥(pisotConjugates β), γ.1 ^ (m : ℕ) * w.1 γ).re := by
  rfl

/-- Coercing `pisotRho β w m` to `ℂ` recovers the exact complex sum `∑ γ, γ ^ m * w γ`. -/
theorem ofReal_pisotRho_apply (β : ℝ) (w : pisotConjugateSubspace β) (m : Fin (pisotDegree β)) :
    (pisotRho β w m : ℂ) = ∑ γ : ↥(pisotConjugates β), γ.1 ^ (m : ℕ) * w.1 γ := by
  apply Complex.ext
  · simp
  · rw [Complex.ofReal_im, sum_pisotConjugates_pow_mul_im]

/-- For a Pisot number `β`, the Vandermonde linear map `pisotRho β` is bijective. -/
theorem pisotRho_bijective {β : ℝ} (hβ : TauCeti.IsPisot β) :
    Function.Bijective (pisotRho β) := by
  classical
  let r := pisotDegree β
  have hcard : Fintype.card ↥(pisotConjugates β) = r := by
    rw [Fintype.card_coe, card_pisotConjugates hβ]
  let e_idx : Fin r ≃ ↥(pisotConjugates β) := (Fintype.equivFinOfCardEq hcard).symm
  let v : Fin r → ℂ := fun i ↦ (e_idx i).1
  have hv_inj : Function.Injective v := Subtype.val_injective.comp e_idx.injective
  let V : Matrix (Fin r) (Fin r) ℂ := (Matrix.vandermonde v).transpose
  have hdet : V.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hv_inj
  have hunit_det : IsUnit V.det := isUnit_iff_ne_zero.mpr hdet
  constructor
  · intro w₁ w₂ hw
    have hw0 : pisotRho β (w₁ - w₂) = 0 := by rw [(pisotRho β).map_sub, hw, sub_self]
    let u : Fin r → ℂ := fun i ↦ (w₁ - w₂).1 (e_idx i)
    have hVu : V.mulVec u = 0 := by
      ext m; change ∑ i : Fin r, v i ^ (m : ℕ) * (w₁ - w₂).1 (e_idx i) = 0
      rw [e_idx.sum_comp (fun γ ↦ γ.1 ^ (m : ℕ) * (w₁ - w₂).1 γ),
        ← ofReal_pisotRho_apply β (w₁ - w₂) m, hw0, Pi.zero_apply, Complex.ofReal_zero]
    have hu0 : u = 0 := by
      calc u = (V⁻¹ * V).mulVec u := by rw [Matrix.nonsing_inv_mul V hunit_det, Matrix.one_mulVec]
        _ = V⁻¹.mulVec (V.mulVec u) := (Matrix.mulVec_mulVec u V⁻¹ V).symm
        _ = 0 := by rw [hVu, Matrix.mulVec_zero]
    apply Subtype.ext; ext γ
    have hi := congrFun hu0 (e_idx.symm γ)
    dsimp [u] at hi; rwa [e_idx.apply_symm_apply, sub_eq_zero] at hi
  · intro y
    let y_c : Fin r → ℂ := fun m ↦ (y m : ℂ)
    let u : Fin r → ℂ := V⁻¹.mulVec y_c
    let w₀ : ↥(pisotConjugates β) → ℂ := fun γ ↦ u (e_idx.symm γ)
    have hVu : V.mulVec u = y_c := by
      dsimp [u]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv V hunit_det, Matrix.one_mulVec]
    have hsum_w₀ : ∀ m : Fin r, ∑ γ : ↥(pisotConjugates β), γ.1 ^ (m : ℕ) * w₀ γ = (y m : ℂ) := by
      intro m; rw [← e_idx.sum_comp (fun γ ↦ γ.1 ^ (m : ℕ) * w₀ γ)]
      simpa [w₀, v, V, Matrix.mulVec, dotProduct, y_c] using congrFun hVu m
    have hw₀_mem : w₀ ∈ pisotConjugateSubspace β := by
      let u' : Fin r → ℂ := fun i ↦ star (w₀ (pisotConjPerm β (e_idx i)))
      have hVu' : V.mulVec u' = y_c := by
        ext m; change ∑ i : Fin r, v i ^ (m : ℕ) * star (w₀ (pisotConjPerm β (e_idx i))) = (y m : ℂ)
        rw [e_idx.sum_comp (fun γ ↦ γ.1 ^ (m : ℕ) * star (w₀ (pisotConjPerm β γ))),
          ← (pisotConjPerm β).sum_comp (fun γ ↦ γ.1 ^ (m : ℕ) * star (w₀ (pisotConjPerm β γ)))]
        have hinv : ∑ γ : ↥(pisotConjugates β),
            (pisotConjPerm β γ).1 ^ (m : ℕ) * star (w₀ (pisotConjPerm β (pisotConjPerm β γ))) =
            star (∑ γ : ↥(pisotConjugates β), γ.1 ^ (m : ℕ) * w₀ γ) := by
          rw [Complex.star_def, map_sum]
          refine Finset.sum_congr rfl fun γ _ ↦ ?_
          rw [pisotConjPerm_apply_apply, ← Complex.star_def, star_mul', star_pow]; rfl
        rw [hinv, hsum_w₀ m, Complex.star_def, Complex.conj_ofReal]
      have hu_eq : u' = u := by
        calc u' = (V⁻¹ * V).mulVec u' := by
              rw [Matrix.nonsing_inv_mul V hunit_det, Matrix.one_mulVec]
          _ = V⁻¹.mulVec (V.mulVec u') := (Matrix.mulVec_mulVec u' V⁻¹ V).symm
          _ = u := by rw [hVu']
      intro γ
      have hγ := congrFun hu_eq (e_idx.symm (pisotConjPerm β γ))
      dsimp only [u'] at hγ; rw [e_idx.apply_symm_apply, pisotConjPerm_apply_apply] at hγ
      exact (by simpa [w₀] using hγ : star (w₀ γ) = w₀ (pisotConjPerm β γ)).symm
    refine ⟨⟨w₀, hw₀_mem⟩, ?_⟩
    ext m; rw [pisotRho_apply, hsum_w₀ m, Complex.ofReal_re]

/-- Bundled continuous `ℝ`-linear isomorphism
`pisotConjugateSubspace β ≃L[ℝ] (Fin (pisotDegree β) → ℝ)` given by the Vandermonde map
`pisotRho β`. -/
def pisotRhoEquiv {β : ℝ} (hβ : TauCeti.IsPisot β) :
    pisotConjugateSubspace β ≃L[ℝ] (Fin (pisotDegree β) → ℝ) :=
  (LinearEquiv.ofBijective (pisotRho β) (pisotRho_bijective hβ)).toContinuousLinearEquiv

/-- Definitional unfolding of `pisotRhoEquiv`. -/
theorem pisotRhoEquiv_def {β : ℝ} (hβ : TauCeti.IsPisot β) :
    pisotRhoEquiv hβ =
      (LinearEquiv.ofBijective (pisotRho β) (pisotRho_bijective hβ)).toContinuousLinearEquiv := by
  rfl

/-- Evaluation of `pisotRhoEquiv hβ` agrees with `pisotRho β`. -/
@[simp, grind =]
theorem pisotRhoEquiv_apply {β : ℝ} (hβ : TauCeti.IsPisot β) (w : pisotConjugateSubspace β) :
    pisotRhoEquiv hβ w = pisotRho β w := by
  rfl

/-- Coercing `pisotRhoEquiv hβ` to a function gives `pisotRho β`. -/
theorem coe_pisotRhoEquiv {β : ℝ} (hβ : TauCeti.IsPisot β) :
    (pisotRhoEquiv hβ : pisotConjugateSubspace β → (Fin (pisotDegree β) → ℝ)) = pisotRho β := by
  rfl

/-- The real dimension of `pisotConjugateSubspace β` equals `pisotDegree β`. -/
theorem finrank_pisotConjugateSubspace {β : ℝ} (hβ : TauCeti.IsPisot β) :
    Module.finrank ℝ (pisotConjugateSubspace β) = pisotDegree β := by
  simpa using (pisotRhoEquiv hβ).toLinearEquiv.finrank_eq

/-- Continuous `ℝ`-linear projection extracting the real `β`-coordinate `Re (w β)` from
`w : pisotConjugateSubspace β`. -/
def pisotBetaCoord {β : ℝ} (hβ : TauCeti.IsPisot β) : pisotConjugateSubspace β →L[ℝ] ℝ :=
  Complex.reCLM.comp
    ((ContinuousLinearMap.proj ⟨(β : ℂ), ofReal_mem_pisotConjugates hβ⟩).comp
      (pisotConjugateSubspace β).subtypeL)

/-- Definitional unfolding of `pisotBetaCoord`. -/
theorem pisotBetaCoord_def {β : ℝ} (hβ : TauCeti.IsPisot β) :
    pisotBetaCoord hβ =
      Complex.reCLM.comp
        ((ContinuousLinearMap.proj ⟨(β : ℂ), ofReal_mem_pisotConjugates hβ⟩).comp
          (pisotConjugateSubspace β).subtypeL) := by
  rfl

/-- Pointwise evaluation of `pisotBetaCoord`. -/
@[simp, grind =]
theorem pisotBetaCoord_apply {β : ℝ} (hβ : TauCeti.IsPisot β) (w : pisotConjugateSubspace β) :
    pisotBetaCoord hβ w = (w.1 ⟨(β : ℂ), ofReal_mem_pisotConjugates hβ⟩).re := by
  rfl

/-- At the real root `(β : ℂ)`, every `w : pisotConjugateSubspace β` has zero imaginary part. -/
theorem pisotBetaCoord_im_eq_zero {β : ℝ} (hβ : TauCeti.IsPisot β)
    (w : pisotConjugateSubspace β) :
    (w.1 ⟨(β : ℂ), ofReal_mem_pisotConjugates hβ⟩).im = 0 := by
  have hw := w.2 ⟨(β : ℂ), ofReal_mem_pisotConjugates hβ⟩
  have hself : (⟨star (β : ℂ),
      star_mem_pisotConjugates_iff.mpr (ofReal_mem_pisotConjugates hβ)⟩ :
        ↥(pisotConjugates β)) = ⟨(β : ℂ), ofReal_mem_pisotConjugates hβ⟩ := by
    ext; simp
  rw [hself] at hw
  exact Complex.conj_eq_iff_im.mp hw.symm

/-- Coercing `pisotBetaCoord hβ w` to `ℂ` recovers `w.1 ⟨(β : ℂ), _⟩`. -/
@[grind =]
theorem ofReal_pisotBetaCoord_apply {β : ℝ} (hβ : TauCeti.IsPisot β)
    (w : pisotConjugateSubspace β) :
    (pisotBetaCoord hβ w : ℂ) = w.1 ⟨(β : ℂ), ofReal_mem_pisotConjugates hβ⟩ := by
  apply Complex.ext
  · simp
  · rw [Complex.ofReal_im, pisotBetaCoord_im_eq_zero hβ w]

/-- If a Borel measure `μ₀` on `pisotConjugateSubspace β` pushes forward under `pisotRhoEquiv hβ`
and `torusQuot (pisotDegree β)` to Haar measure `volume` on the torus, then its pushforward under
`pisotBetaCoord hβ` is absolutely continuous with respect to Lebesgue measure on `ℝ`. -/
theorem absolutelyContinuous_map_pisotBetaCoord_of_map_torusQuot_pisotRho {β : ℝ}
    (hβ : TauCeti.IsPisot β) {μ₀ : Measure (pisotConjugateSubspace β)}
    (h : (μ₀.map (pisotRhoEquiv hβ)).map (torusQuot (pisotDegree β)) = volume) :
    μ₀.map (pisotBetaCoord hβ) ≪ (volume : Measure ℝ) := by
  classical
  let r := pisotDegree β
  let η : Measure (Fin r → ℝ) := μ₀.map (pisotRhoEquiv hβ)
  have hη : η ≪ (volume : Measure (Fin r → ℝ)) :=
    absolutelyContinuous_of_map_torusQuot_eq_volume h
  let L : (Fin r → ℝ) →L[ℝ] ℝ :=
    (pisotBetaCoord hβ).comp (pisotRhoEquiv hβ).symm.toContinuousLinearMap
  have hmap_L : μ₀.map (pisotBetaCoord hβ) = η.map L := by
    dsimp only [η]
    rw [Measure.map_map L.continuous.measurable (pisotRhoEquiv hβ).continuous.measurable]
    congr 1; ext w
    exact ((pisotBetaCoord hβ).congr_arg ((pisotRhoEquiv hβ).symm_apply_apply w)).symm
  let w₁ : pisotConjugateSubspace β :=
    ⟨fun γ ↦ if γ.1 = (β : ℂ) then 1 else 0, fun γ ↦ by
      change (if star γ.1 = (β : ℂ) then (1 : ℂ) else 0) =
        star (if γ.1 = (β : ℂ) then (1 : ℂ) else 0)
      have hiff : star γ.1 = (β : ℂ) ↔ γ.1 = (β : ℂ) :=
        ⟨fun hs ↦ by simpa using congrArg star hs, fun hs ↦ by rw [hs]; simp⟩
      by_cases hγ : γ.1 = (β : ℂ)
      · rw [ite_eq_left (hiff.mpr hγ), ite_eq_left hγ, star_one]
      · rw [ite_eq_right (mt hiff.mp hγ), ite_eq_right hγ, star_zero]⟩
  have hLw₁ : L (pisotRhoEquiv hβ w₁) = 1 := by
    change pisotBetaCoord hβ ((pisotRhoEquiv hβ).symm (pisotRhoEquiv hβ w₁)) = 1
    rw [(pisotRhoEquiv hβ).symm_apply_apply, pisotBetaCoord_apply]; simp [w₁]
  have hex_i₀ : ∃ i₀ : Fin r, L (Pi.single i₀ 1) ≠ 0 := by
    by_contra! hall
    have hdecomp : pisotRhoEquiv hβ w₁ =
        ∑ i : Fin r, (pisotRhoEquiv hβ w₁ i) • Pi.single i (1 : ℝ) := by
      ext j; simp [Pi.single_apply]
    have hzero : L (pisotRhoEquiv hβ w₁) = 0 := by
      rw [hdecomp, map_sum]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [L.map_smul, hall i, smul_eq_mul, mul_zero]
    exact one_ne_zero (hLw₁.symm.trans hzero)
  obtain ⟨i₀, hi₀⟩ := hex_i₀
  let c₀ : ℝ := L (Pi.single i₀ 1)
  let A_lin : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℝ) :=
    { toFun := fun v j ↦ if j = i₀ then L v else v j
      map_add' := fun u v ↦ by ext j; by_cases hj : j = i₀ <;> simp [hj]
      map_smul' := fun c v ↦ by ext j; by_cases hj : j = i₀ <;> simp [hj] }
  let B_fun : (Fin r → ℝ) → (Fin r → ℝ) := fun u j ↦
    if j = i₀ then c₀⁻¹ * (u i₀ - L (fun k ↦ if k = i₀ then 0 else u k)) else u j
  have hleft : Function.LeftInverse B_fun A_lin := fun v ↦ by
    ext j
    by_cases hj : j = i₀
    · subst hj; dsimp [B_fun, A_lin]; simp only [ite_true]
      have hfun_eq : (fun k ↦ if k = j then 0 else if k = j then L v else v k) =
          fun k ↦ if k = j then 0 else v k := by ext k; by_cases hk : k = j <;> simp [hk]
      have hv_split : v - (fun k ↦ if k = j then 0 else v k) = (v j) • Pi.single j (1 : ℝ) := by
        ext k; by_cases hk : k = j
        · subst hk; simp
        · simp [hk]
      rw [hfun_eq, ← L.map_sub, hv_split, L.map_smul, smul_eq_mul]
      change c₀⁻¹ * (v j * c₀) = v j
      rw [mul_comm (v j) c₀, ← mul_assoc, inv_mul_cancel₀ hi₀, one_mul]
    · dsimp [B_fun, A_lin]; rw [ite_eq_right hj, ite_eq_right hj]
  have hright : Function.RightInverse B_fun A_lin := fun u ↦ by
    ext j
    by_cases hj : j = i₀
    · subst hj; dsimp [A_lin]; rw [ite_eq_left rfl]
      let u' : Fin r → ℝ := fun k ↦ if k = j then 0 else u k
      have hB_split : B_fun u = u' + (c₀⁻¹ * (u j - L u')) • Pi.single j (1 : ℝ) := by
        ext k; by_cases hk : k = j
        · subst hk; simp [B_fun, u']
        · simp [B_fun, u', hk]
      rw [hB_split, map_add, L.map_smul, smul_eq_mul]
      have hc₀_cancel : c₀⁻¹ * (u j - L u') * L (Pi.single j 1) = u j - L u' := by
        change c₀⁻¹ * (u j - L u') * c₀ = u j - L u'
        rw [mul_comm (c₀⁻¹ * (u j - L u')) c₀, ← mul_assoc, mul_inv_cancel₀ hi₀, one_mul]
      linarith [hc₀_cancel]
    · dsimp [A_lin, B_fun]; rw [ite_eq_right hj, ite_eq_right hj]
  let eA : (Fin r → ℝ) ≃L[ℝ] (Fin r → ℝ) :=
    (LinearEquiv.ofBijective A_lin ⟨hleft.injective, hright.surjective⟩).toContinuousLinearEquiv
  have hη_eA : η.map eA ≪ (volume : Measure (Fin r → ℝ)) := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hvol ↦ ?_
    rw [Measure.map_apply eA.continuous.measurable hs]
    exact hη (by rw [Measure.addHaar_preimage_continuousLinearEquiv volume eA s, hvol, mul_zero])
  have heval := absolutelyContinuous_map_eval hη_eA i₀
  have hcomp : (η.map eA).map (fun u ↦ u i₀) = η.map L := by
    rw [Measure.map_map (measurable_pi_apply i₀) eA.continuous.measurable]
    congr 1; ext v; change A_lin v i₀ = L v; simp [A_lin]
  rwa [hmap_L, ← hcomp]

/-! ### Section 5: Companion hyperbolic toral endomorphism -/

/-- The `q`-th negated lower coefficient `-(minpoly ℤ β).coeff q` of `minpoly ℤ β`, so that
`β ^ r = ∑ q, pisotMinpolyCoeff β q * β ^ q` for a Pisot number `β` of degree `r`. -/
def pisotMinpolyCoeff (β : ℝ) (q : Fin (pisotDegree β)) : ℤ := -(minpoly ℤ β).coeff (q : ℕ)

/-- Definitional unfolding of `pisotMinpolyCoeff`. -/
theorem pisotMinpolyCoeff_def (β : ℝ) (q : Fin (pisotDegree β)) :
    pisotMinpolyCoeff β q = -(minpoly ℤ β).coeff (q : ℕ) := by rfl

/-- Every complex Galois conjugate `γ ∈ pisotConjugates β` of a Pisot number `β` satisfies the
minimal-polynomial recurrence `γ ^ pisotDegree β = ∑ q, pisotMinpolyCoeff β q * γ ^ q`. -/
theorem pow_pisotDegree_eq_sum_pisotMinpolyCoeff {β : ℝ} (hβ : TauCeti.IsPisot β) {γ : ℂ}
    (hγ : γ ∈ pisotConjugates β) :
    γ ^ pisotDegree β = ∑ q : Fin (pisotDegree β), (pisotMinpolyCoeff β q : ℂ) * γ ^ (q : ℕ) := by
  let M : ℤ[X] := minpoly ℤ β
  have hM_deg : M.natDegree = pisotDegree β := (pisotDegree_eq_natDegree_minpoly_int hβ).symm
  have haeval : aeval γ M = 0 := by
    have h0 : aeval γ (minpoly ℚ β) = 0 := (mem_rootSet.mp (mem_pisotConjugates_iff.mp hγ)).2
    rwa [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hβ.isIntegral,
      aeval_map_algebraMap ℚ γ M] at h0
  have hexpand : aeval γ M =
      (∑ i ∈ Finset.range (pisotDegree β), (M.coeff i : ℂ) * γ ^ i) + γ ^ pisotDegree β := by
    conv_lhs => rw [M.as_sum_range, hM_deg, map_sum, Finset.sum_range_succ]
    have hlead : M.coeff (pisotDegree β) = 1 := hM_deg ▸ (minpoly.monic hβ.isIntegral).leadingCoeff
    simp [hlead]
  rw [haeval, ← Fin.sum_univ_eq_sum_range (fun i ↦ (M.coeff i : ℂ) * γ ^ i)] at hexpand
  have hneg : γ ^ pisotDegree β =
      -(∑ q : Fin (pisotDegree β), (M.coeff (q : ℕ) : ℂ) * γ ^ (q : ℕ)) := by
    linear_combination -hexpand
  rw [hneg, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun q _ ↦ by simp [M, pisotMinpolyCoeff_def]

/-- Minimal-equation identity `β ^ pisotDegree β = ∑ q, pisotMinpolyCoeff β q * β ^ q` for a Pisot
number `β`. -/
theorem beta_pow_pisotDegree_eq_sum_pisotMinpolyCoeff {β : ℝ} (hβ : TauCeti.IsPisot β) :
    β ^ pisotDegree β = ∑ q : Fin (pisotDegree β), (pisotMinpolyCoeff β q : ℝ) * β ^ (q : ℕ) :=
  Complex.ofReal_injective <| by
    simpa using pow_pisotDegree_eq_sum_pisotMinpolyCoeff hβ (ofReal_mem_pisotConjugates hβ)

/-- The companion `ℝ`-linear endomorphism on `Fin (pisotDegree β) → ℝ` shifting coordinates
`m < r - 1` to `m + 1` and mapping the final coordinate to `∑ q, pisotMinpolyCoeff β q * v q`. -/
def pisotCompanionLinear (β : ℝ) :
    (Fin (pisotDegree β) → ℝ) →ₗ[ℝ] (Fin (pisotDegree β) → ℝ) where
  toFun v m :=
    if h : (m : ℕ) + 1 < pisotDegree β then v ⟨(m : ℕ) + 1, h⟩
    else ∑ q : Fin (pisotDegree β), (pisotMinpolyCoeff β q : ℝ) * v q
  map_add' u v := by
    ext m; simp only [Pi.add_apply]
    split_ifs with h <;> [rfl; simp [mul_add, Finset.sum_add_distrib]]
  map_smul' c v := by
    ext m; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs with h
    · rfl
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by ring

/-- Definitional unfolding of `pisotCompanionLinear`. -/
theorem pisotCompanionLinear_def (β : ℝ) :
    (pisotCompanionLinear β : (Fin (pisotDegree β) → ℝ) → (Fin (pisotDegree β) → ℝ)) =
      fun (v : Fin (pisotDegree β) → ℝ) (m : Fin (pisotDegree β)) ↦
        if h : (m : ℕ) + 1 < pisotDegree β then v ⟨(m : ℕ) + 1, h⟩
        else ∑ q : Fin (pisotDegree β), (pisotMinpolyCoeff β q : ℝ) * v q := by rfl

/-- Coordinatewise evaluation of `pisotCompanionLinear`. -/
@[simp, grind =]
theorem pisotCompanionLinear_apply (β : ℝ) (v : Fin (pisotDegree β) → ℝ)
    (m : Fin (pisotDegree β)) :
    pisotCompanionLinear β v m =
      if h : (m : ℕ) + 1 < pisotDegree β then v ⟨(m : ℕ) + 1, h⟩
      else ∑ q : Fin (pisotDegree β), (pisotMinpolyCoeff β q : ℝ) * v q := by rfl

/-- Diagonal Galois-conjugate multiplication `(w γ)_{γ} ↦ (γ * w γ)_{γ}` as an `ℝ`-linear
endomorphism of `pisotConjugateSubspace β`. -/
def pisotMulConj (β : ℝ) : pisotConjugateSubspace β →ₗ[ℝ] pisotConjugateSubspace β where
  toFun w := ⟨fun γ ↦ γ.1 * w.1 γ, fun γ ↦ by
    change star γ.1 * w.1 ⟨star γ.1, star_mem_pisotConjugates_iff.mpr γ.2⟩ = star (γ.1 * w.1 γ)
    rw [w.2 γ, star_mul']⟩
  map_add' u v := Subtype.ext <| funext fun γ ↦ mul_add γ.1 (u.1 γ) (v.1 γ)
  map_smul' c v := Subtype.ext <| funext fun γ ↦ by simp; ring

/-- Definitional unfolding of `pisotMulConj` on underlying functions. -/
theorem pisotMulConj_def (β : ℝ) (w : pisotConjugateSubspace β) :
    (pisotMulConj β w : ↥(pisotConjugates β) → ℂ) = fun γ ↦ γ.1 * w.1 γ := by rfl

/-- Coordinatewise evaluation of `pisotMulConj`. -/
@[simp, grind =]
theorem pisotMulConj_apply (β : ℝ) (w : pisotConjugateSubspace β) (γ : ↥(pisotConjugates β)) :
    (pisotMulConj β w).1 γ = γ.1 * w.1 γ := by rfl

/-- The Vandermonde linear map `pisotRho β` intertwines diagonal conjugate multiplication
`pisotMulConj β` with the companion linear map `pisotCompanionLinear β`. -/
theorem pisotRho_pisotMulConj {β : ℝ} (hβ : TauCeti.IsPisot β) (w : pisotConjugateSubspace β) :
    pisotRho β (pisotMulConj β w) = pisotCompanionLinear β (pisotRho β w) := by
  ext m; apply Complex.ofReal_injective
  rw [ofReal_pisotRho_apply, pisotCompanionLinear_apply]
  have hlhs : ∑ γ : ↥(pisotConjugates β), γ.1 ^ (m : ℕ) * (pisotMulConj β w).1 γ =
      ∑ γ : ↥(pisotConjugates β), γ.1 ^ ((m : ℕ) + 1) * w.1 γ :=
    Finset.sum_congr rfl fun γ _ ↦ by rw [pisotMulConj_apply, pow_succ, mul_assoc]
  rw [hlhs]
  split_ifs with h
  · rw [ofReal_pisotRho_apply]
  · have hm : (m : ℕ) + 1 = pisotDegree β := by omega
    rw [hm, Complex.ofReal_sum]
    have hexp : ∑ γ : ↥(pisotConjugates β), γ.1 ^ pisotDegree β * w.1 γ =
        ∑ γ : ↥(pisotConjugates β),
          ∑ q : Fin (pisotDegree β), (pisotMinpolyCoeff β q : ℂ) * (γ.1 ^ (q : ℕ) * w.1 γ) :=
      Finset.sum_congr rfl fun γ _ ↦ by
        rw [pow_pisotDegree_eq_sum_pisotMinpolyCoeff hβ γ.2, Finset.sum_mul]
        exact Finset.sum_congr rfl fun q _ ↦ mul_assoc _ _ _
    rw [hexp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← Finset.mul_sum, ← ofReal_pisotRho_apply, Complex.ofReal_mul, Complex.ofReal_intCast]

/-- The companion hyperbolic toral endomorphism on `UnitAddTorus (Fin (pisotDegree β))` induced by
`pisotCompanionLinear β` modulo `ℤ ^ (pisotDegree β)`. -/
def pisotToralMap (β : ℝ) :
    UnitAddTorus (Fin (pisotDegree β)) →+ UnitAddTorus (Fin (pisotDegree β)) where
  toFun t m :=
    if h : (m : ℕ) + 1 < pisotDegree β then t ⟨(m : ℕ) + 1, h⟩
    else ∑ q : Fin (pisotDegree β), pisotMinpolyCoeff β q • t q
  map_zero' := by ext m; split_ifs with h <;> simp
  map_add' s t := by
    ext m; simp only [Pi.add_apply]
    split_ifs with h <;> [rfl; simp [smul_add, Finset.sum_add_distrib]]

/-- Definitional unfolding of `pisotToralMap`. -/
theorem pisotToralMap_def (β : ℝ) :
    (pisotToralMap β :
      UnitAddTorus (Fin (pisotDegree β)) → UnitAddTorus (Fin (pisotDegree β))) =
      fun (t : UnitAddTorus (Fin (pisotDegree β))) (m : Fin (pisotDegree β)) ↦
        if h : (m : ℕ) + 1 < pisotDegree β then t ⟨(m : ℕ) + 1, h⟩
        else ∑ q : Fin (pisotDegree β), pisotMinpolyCoeff β q • t q := by rfl

/-- Coordinatewise evaluation of `pisotToralMap`. -/
@[simp, grind =]
theorem pisotToralMap_apply (β : ℝ) (t : UnitAddTorus (Fin (pisotDegree β)))
    (m : Fin (pisotDegree β)) :
    pisotToralMap β t m =
      if h : (m : ℕ) + 1 < pisotDegree β then t ⟨(m : ℕ) + 1, h⟩
      else ∑ q : Fin (pisotDegree β), pisotMinpolyCoeff β q • t q := by rfl

/-- `pisotToralMap β` is continuous. -/
theorem continuous_pisotToralMap (β : ℝ) : Continuous (pisotToralMap β) := by
  refine continuous_pi fun m ↦ ?_
  by_cases h : (m : ℕ) + 1 < pisotDegree β
  · simpa [pisotToralMap_apply, h] using continuous_apply (⟨(m : ℕ) + 1, h⟩ : Fin (pisotDegree β))
  · have hsum : ∀ s : Finset (Fin (pisotDegree β)),
        Continuous (fun t : UnitAddTorus (Fin (pisotDegree β)) ↦
          ∑ q ∈ s, pisotMinpolyCoeff β q • t q) := fun s ↦ by
      induction s using Finset.induction with
      | empty => simpa using continuous_const
      | @insert q s hq ih =>
        have hq_cont : Continuous (fun t : UnitAddTorus (Fin (pisotDegree β)) ↦
            pisotMinpolyCoeff β q • t q) := (continuous_zsmul _).comp (continuous_apply q)
        simpa only [Finset.sum_insert hq, Pi.add_def] using hq_cont.add ih
    simpa [pisotToralMap_apply, h] using hsum Finset.univ

/-- `pisotToralMap β` is measurable. -/
theorem measurable_pisotToralMap (β : ℝ) : Measurable (pisotToralMap β) :=
  (continuous_pisotToralMap β).measurable

/-- The torus projection `torusQuot (pisotDegree β)` intertwines `pisotCompanionLinear β` on
`Fin (pisotDegree β) → ℝ` with `pisotToralMap β` on `UnitAddTorus (Fin (pisotDegree β))`. -/
theorem torusQuot_pisotCompanionLinear (β : ℝ) (v : Fin (pisotDegree β) → ℝ) :
    torusQuot (pisotDegree β) (pisotCompanionLinear β v) =
      pisotToralMap β (torusQuot (pisotDegree β) v) := by
  ext m; rw [torusQuot_apply, pisotCompanionLinear_apply, pisotToralMap_apply]
  split_ifs with h
  · rfl
  · let mkHom : ℝ →+ UnitAddCircle := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))
    change mkHom (∑ q : Fin (pisotDegree β), (pisotMinpolyCoeff β q : ℝ) * v q) =
      ∑ q : Fin (pisotDegree β), pisotMinpolyCoeff β q • mkHom (v q)
    rw [map_sum]; exact Finset.sum_congr rfl fun q _ ↦ by rw [← zsmul_eq_mul, map_zsmul]

/-- Projected to `UnitAddTorus (Fin (pisotDegree β))`, the Vandermonde map `pisotRho β` intertwines
diagonal conjugate multiplication `pisotMulConj β` with `pisotToralMap β`. -/
theorem torusQuot_pisotRho_pisotMulConj {β : ℝ} (hβ : TauCeti.IsPisot β)
    (w : pisotConjugateSubspace β) :
    torusQuot (pisotDegree β) (pisotRho β (pisotMulConj β w)) =
      pisotToralMap β (torusQuot (pisotDegree β) (pisotRho β w)) := by
  rw [pisotRho_pisotMulConj hβ w, torusQuot_pisotCompanionLinear]

end Papers.arxiv_1908_09023

end

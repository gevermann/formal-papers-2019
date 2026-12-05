module

public import Papers.arxiv_1911_03401.PointPlaneDecomposition

import Mathlib.Tactic.Positivity

/-!
# Affine Group Energy Bounds and Product-Set Growth

Establishes the main affine-group energy bound, its Cartesian-product threshold specialization,
and the product/ratio-set growth and large-coset corollaries from Section 2 and the conclusion of
Section 3 of Giorgis Petridis, Oliver Roche-Newton, Misha Rudnev, and Audie Warren, *An Energy
Bound in the Affine Group* (`main.tex`).

## Main declarations

- **Coset–line cardinality bridges**:
  `ncard_mem_smul_unipotentSubgroup_eq_pointLineIncidences`,
  `ncard_mem_smul_maximalTorus_eq_pointLineIncidences`,
  `ncard_mem_op_smul_maximalTorus_eq_pointLineIncidences`,
  `pointLineIncidences_verticalLine_zero`,
  `forall_pointLineIncidences_verticalLine_le_iff`,
  `forall_pointLineIncidences_nonVerticalLine_le_iff_leftTorus`,
  `forall_pointLineIncidences_nonVerticalLine_le_iff_rightTorus`,
  `forall_ncard_leftTorus_le_iff_rightTorus`.
- **Main affine energy bound**:
  `exists_const_max_affineEnergy_prodEnergy_le_of_nonVertical_vertical`,
  `exists_const_max_affineEnergy_prodEnergy_le`,
  `exists_const_max_affineEnergy_prodEnergy_le_of_coset`,
  `exists_const_max_affineEnergy_prodEnergy_le_charZero`,
  `exists_const_max_affineEnergy_prodEnergy_le_zmod`.
- **Cartesian product threshold**:
  `affineCartesian`, `affineCartesian_def`, `mem_affineCartesian_iff`,
  `card_affineCartesian`, `pointLineIncidences_affineCartesian_verticalLine_le`,
  `pointLineIncidences_affineCartesian_nonVerticalLine_le`,
  `exists_const_affineEnergy_cartesian_le`,
  `exists_const_affineEnergy_cartesian_le_of_card_le`.
- **Product/ratio-set growth and large-coset dichotomy**:
  `exists_const_min_ncard_mul_inv_mul_ge_of_charP`,
  `exists_const_min_card_mul_inv_mul_ge_zmod`,
  `exists_const_large_coset_of_ncard_mul_le_of_charP`,
  `exists_const_large_coset_of_card_mul_le_zmod`,
  `exists_const_large_coset_of_card_mul_eq_zmod`.
- **Intended-domain non-vacuity witnesses**:
  `quadruple_rat_affineEnergy_witness`, `exists_affineEnergy_witness_zmod7`.

## Source correspondence

- `main.tex`, Section 2 (lines 113–153) & Section 3 (lines 334–344):
  - Footnote 2 (line 144): `ncard_mem_*`, `forall_*`.
  -  (lines 124–130, 334–343): `exists_const_max_affineEnergy_prodEnergy_le*`.
  -  (lines 114–116, 131): `affineCartesian`,
    `exists_const_affineEnergy_cartesian_le*`.
  -  (lines 146–152): `exists_const_min_*`, `exists_const_large_coset_*`.

## Formalization Notes

- In  (line 149 of `main.tex`), the printed bound
  states `\min\{|AA|, |A^{-1}A|\} \gg m^{-1/2}|A|^{3/2} + M^{-1}|A|^2` with `+` instead of `\min`.
  Inverting `|A|^4 / \min\{|AA|, |A^{-1}A|\} \ll m^{1/2}|A|^{5/2} + M|A|^2` yields
  `\min\{m^{-1/2}|A|^{3/2}, M^{-1}|A|^2\}`, not their sum (e.g. an arithmetic progression in a
  unipotent coset has `m = |A|`, `M = 1`, `|AA| = 2|A| - 1`, contradicting `|AA| \gg |A| + |A|^2`;
  see `Errata.lean` and `README.md#formalization-notes`). Here
  `exists_const_min_ncard_mul_inv_mul_ge_of_charP` and
  `exists_const_min_card_mul_inv_mul_ge_zmod` formalize the repaired `\min` inequality, implying
  the unmodified second sentence of  (line 151) in
  `exists_const_large_coset_of_ncard_mul_le_of_charP`,
  `exists_const_large_coset_of_card_mul_le_zmod`, and
  `exists_const_large_coset_of_card_mul_eq_zmod`.
-/

public section

namespace Papers.arxiv_1911_03401

open scoped Pointwise

/-! ### 1. Coset–Line Cardinality Bridges -/

section CosetLineBridges

open AffineEquiv

variable {F : Type*} [Field F]

private lemma ncard_mem_preimage_eq_pointLineIncidences (A : Finset (F ≃ᵃ[F] F))
    (ℓ : AffineSubspace F (F × F)) :
    {a | a ∈ A ∧ a ∈ toPoint ⁻¹' (ℓ : Set (F × F))}.ncard =
      AffineSubspace.pointLineIncidences (A.map toPoint) {ℓ} := by
  classical
  rw [AffineSubspace.pointLineIncidences_singleton_right, Finset.filter_map, Finset.card_map,
    ← Set.ncard_coe_finset]
  congr 1; ext a; simp

/-- Cardinality of `A ∩ (g • unipotentSubgroup F)` equals planar incidences with `x = slope g`. -/
theorem ncard_mem_smul_unipotentSubgroup_eq_pointLineIncidences
    (A : Finset (F ≃ᵃ[F] F)) (g : F ≃ᵃ[F] F) :
    {a | a ∈ A ∧ a ∈ g • (unipotentSubgroup F : Set _)}.ncard =
      AffineSubspace.pointLineIncidences (A.map toPoint)
        {verticalLine (slope g : F)} := by
  rw [smul_unipotentSubgroup_eq_preimage_verticalLine]
  exact ncard_mem_preimage_eq_pointLineIncidences A _

/-- Cardinality of `A ∩ (g • maximalTorus x)` equals planar incidences with
`y = -x * X + (slope g * x + intercept g)`. -/
theorem ncard_mem_smul_maximalTorus_eq_pointLineIncidences
    (A : Finset (F ≃ᵃ[F] F)) (g : F ≃ᵃ[F] F) (x : F) :
    {a | a ∈ A ∧ a ∈ g • (maximalTorus x : Set _)}.ncard =
      AffineSubspace.pointLineIncidences (A.map toPoint)
        {nonVerticalLine (-x) ((slope g : F) * x + intercept g)} := by
  rw [smul_maximalTorus_eq_preimage_nonVerticalLine]
  exact ncard_mem_preimage_eq_pointLineIncidences A _

/-- Cardinality of `A ∩ (MulOpposite.op g • maximalTorus y₀)` equals planar incidences with
`y = ((intercept g - y₀) / slope g) * X + y₀`. -/
theorem ncard_mem_op_smul_maximalTorus_eq_pointLineIncidences
    (A : Finset (F ≃ᵃ[F] F)) (g : F ≃ᵃ[F] F) (y₀ : F) :
    {a | a ∈ A ∧ a ∈ MulOpposite.op g • (maximalTorus y₀ : Set _)}.ncard =
      AffineSubspace.pointLineIncidences (A.map toPoint)
        {nonVerticalLine ((intercept g - y₀) / (slope g : F)) y₀} := by
  rw [op_smul_maximalTorus_eq_preimage_nonVerticalLine]
  exact ncard_mem_preimage_eq_pointLineIncidences A _

/-- The vertical line `x = 0` has zero incidences with `A.map toPoint`. -/
@[simp]
theorem pointLineIncidences_verticalLine_zero (A : Finset (F ≃ᵃ[F] F)) :
    AffineSubspace.pointLineIncidences (A.map toPoint) {verticalLine (0 : F)} =
      0 := by
  classical
  rw [AffineSubspace.pointLineIncidences_singleton_right, Finset.filter_map, Finset.card_map,
    Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro a _; simp [Units.ne_zero (slope a)]

/-- Vertical-line incidence multiplicity `≤ m` is equivalent to unipotent-coset multiplicity
`≤ m`. -/
theorem forall_pointLineIncidences_verticalLine_le_iff (A : Finset (F ≃ᵃ[F] F)) (m : ℕ) :
    (∀ c : F, AffineSubspace.pointLineIncidences (A.map toPoint)
      {verticalLine c} ≤ m) ↔
      ∀ g : F ≃ᵃ[F] F, {a | a ∈ A ∧ a ∈ g • (unipotentSubgroup F : Set _)}.ncard ≤ m := by
  refine ⟨fun h g ↦ by rw [ncard_mem_smul_unipotentSubgroup_eq_pointLineIncidences]; exact h _,
    fun h c ↦ ?_⟩
  by_cases hc : c = 0
  · subst hc; simp
  · let g : F ≃ᵃ[F] F := ofSlopeIntercept (Units.mk0 c hc) 0
    have hcg : (slope g : F) = c := by simp [g]
    rw [← hcg, ← ncard_mem_smul_unipotentSubgroup_eq_pointLineIncidences A g]; exact h g

/-- Non-vertical line incidence multiplicity `≤ M` is equivalent to left torus-coset multiplicity
`≤ M`. -/
theorem forall_pointLineIncidences_nonVerticalLine_le_iff_leftTorus
    (A : Finset (F ≃ᵃ[F] F)) (M : ℕ) :
    (∀ s b : F, AffineSubspace.pointLineIncidences (A.map toPoint)
      {nonVerticalLine s b} ≤ M) ↔
      ∀ (g : F ≃ᵃ[F] F) (x : F), {a | a ∈ A ∧ a ∈ g • (maximalTorus x : Set _)}.ncard ≤ M := by
  refine ⟨fun h g x ↦ by rw [ncard_mem_smul_maximalTorus_eq_pointLineIncidences]; exact h _ _,
    fun h s b ↦ ?_⟩
  let g : F ≃ᵃ[F] F := ofSlopeIntercept 1 (s + b)
  have hline : nonVerticalLine s b =
      nonVerticalLine (-(-s)) ((slope g : F) * (-s) + intercept g) := by simp [g]
  rw [hline, ← ncard_mem_smul_maximalTorus_eq_pointLineIncidences A g (-s)]; exact h g (-s)

/-- Non-vertical line incidence multiplicity `≤ M` is equivalent to right torus-coset multiplicity
`≤ M`. -/
theorem forall_pointLineIncidences_nonVerticalLine_le_iff_rightTorus
    (A : Finset (F ≃ᵃ[F] F)) (M : ℕ) :
    (∀ s b : F, AffineSubspace.pointLineIncidences (A.map toPoint)
      {nonVerticalLine s b} ≤ M) ↔
      ∀ (g : F ≃ᵃ[F] F) (y₀ : F),
        {a | a ∈ A ∧ a ∈ MulOpposite.op g • (maximalTorus y₀ : Set _)}.ncard ≤ M := by
  refine ⟨fun h g y₀ ↦ by rw [ncard_mem_op_smul_maximalTorus_eq_pointLineIncidences]; exact h _ _,
    fun h s b ↦ ?_⟩
  let g : F ≃ᵃ[F] F := ofSlopeIntercept 1 (s + b)
  have hline : nonVerticalLine s b =
      nonVerticalLine ((intercept g - b) / (slope g : F)) b := by simp [g]
  rw [hline, ← ncard_mem_op_smul_maximalTorus_eq_pointLineIncidences A g b]; exact h g b

/-- Left torus-coset multiplicity `≤ M` is equivalent to right torus-coset multiplicity `≤ M`. -/
theorem forall_ncard_leftTorus_le_iff_rightTorus (A : Finset (F ≃ᵃ[F] F)) (M : ℕ) :
    (∀ (g : F ≃ᵃ[F] F) (x : F), {a | a ∈ A ∧ a ∈ g • (maximalTorus x : Set _)}.ncard ≤ M) ↔
      ∀ (g : F ≃ᵃ[F] F) (y₀ : F),
        {a | a ∈ A ∧ a ∈ MulOpposite.op g • (maximalTorus y₀ : Set _)}.ncard ≤ M :=
  (forall_pointLineIncidences_nonVerticalLine_le_iff_leftTorus A M).symm.trans
    (forall_pointLineIncidences_nonVerticalLine_le_iff_rightTorus A M)

end CosetLineBridges

/-! ### 2. Main Affine Energy Bound -/

section MainEnergyBound

open Finset

universe u

private lemma rpow_three_halves_eq_half_mul_self {x : ℝ} (hx : 0 ≤ x) :
    x ^ (3 / 2 : ℝ) = x ^ (1 / 2 : ℝ) * x := by
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add' hx (by norm_num), Real.rpow_one]

private lemma rpow_half_mul_sq_eq_five_halves {x : ℝ} (hx : 0 ≤ x) :
    x ^ (1 / 2 : ℝ) * x ^ 2 = x ^ (5 / 2 : ℝ) := by
  rw [← Real.rpow_natCast x 2, ← Real.rpow_add' hx (by norm_num : (1 / 2 : ℝ) + (2 : ℕ) ≠ 0)]
  norm_num

private lemma min_mul_sq_le_rpow_half_mul_five_halves {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    min x y * y ^ 2 ≤ x ^ (1 / 2 : ℝ) * y ^ (5 / 2 : ℝ) := by
  have hmin0 : 0 ≤ min x y := le_min hx hy
  have hmin_le : min x y ≤ x ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ) := by
    rw [show min x y = (min x y) ^ (1 / 2 : ℝ) * (min x y) ^ (1 / 2 : ℝ) by
      rw [← Real.rpow_add' hmin0 (by norm_num : (1 / 2 : ℝ) + 1 / 2 ≠ 0)]; norm_num]
    exact mul_le_mul (Real.rpow_le_rpow hmin0 (min_le_left x y) (by norm_num))
      (Real.rpow_le_rpow hmin0 (min_le_right x y) (by norm_num)) (by positivity) (by positivity)
  calc
    min x y * y ^ 2 ≤ x ^ (1 / 2 : ℝ) * (y ^ (1 / 2 : ℝ) * y ^ 2) := by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right hmin_le (sq_nonneg y)
    _ = x ^ (1 / 2 : ℝ) * y ^ (5 / 2 : ℝ) := by rw [rpow_half_mul_sq_eq_five_halves hy]

/-- Uniform affine-group energy bound with separated non-vertical (`≤ M`) and vertical (`≤ m`)
planar line multiplicities over any field `F` of characteristic `p` (`p = 0` or
`m * |A| ≤ p^2`). -/
theorem exists_const_max_affineEnergy_prodEnergy_le_of_nonVertical_vertical :
    ∃ K : ℝ, 0 < K ∧
      ∀ (F : Type u) [Field F] (p : ℕ) [CharP F p]
        (A : Finset (F ≃ᵃ[F] F)) (M m : ℕ),
        (∀ s b : F, AffineSubspace.pointLineIncidences (A.map toPoint)
          {nonVerticalLine s b} ≤ M) →
        (∀ c : F, AffineSubspace.pointLineIncidences (A.map toPoint)
          {verticalLine c} ≤ m) →
        (p ≠ 0 → m * A.card ≤ p ^ 2) →
        (max (affineEnergy A) (prodEnergy A) : ℝ) ≤
          K * ((m : ℝ) ^ (1 / 2 : ℝ) * (A.card : ℝ) ^ (5 / 2 : ℝ) +
            (M : ℝ) * (A.card : ℝ) ^ 2) := by
  obtain ⟨K₀, hK₀pos, hK₀⟩ := exists_const_affineEnergyAt_le_of_nonVertical_vertical.{u}
  refine ⟨2 * K₀, by positivity, fun F _ p _ A M m hM hm hp ↦ ?_⟩
  rw [max_eq_left (Nat.cast_le.mpr (prodEnergy_le_affineEnergy A)),
    affineEnergy_eq_sum_affineEnergyAt, Nat.cast_sum]
  have hsum_card : (∑ C ∈ slopeProdSupport A A, ((affineFiber A C).card : ℝ)) =
      (A.card : ℝ) ^ 2 := by exact_mod_cast sum_card_affineFiber A
  have hsum32 : (∑ C ∈ slopeProdSupport A A, ((affineFiber A C).card : ℝ) ^ (3 / 2 : ℝ)) ≤
      (m : ℝ) ^ (1 / 2 : ℝ) * (A.card : ℝ) ^ (5 / 2 : ℝ) := by
    calc
      (∑ C ∈ slopeProdSupport A A, ((affineFiber A C).card : ℝ) ^ (3 / 2 : ℝ))
          ≤ ∑ C ∈ slopeProdSupport A A,
              ((m : ℝ) ^ (1 / 2 : ℝ) * (A.card : ℝ) ^ (1 / 2 : ℝ)) *
                ((affineFiber A C).card : ℝ) := sum_le_sum fun C _ ↦ by
            have hc0 : (0 : ℝ) ≤ ((affineFiber A C).card : ℝ) := Nat.cast_nonneg _
            rw [rpow_three_halves_eq_half_mul_self hc0]
            refine mul_le_mul_of_nonneg_right ?_ hc0
            rw [← Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg A.card)]
            exact Real.rpow_le_rpow hc0 (by exact_mod_cast card_affineFiber_le C hm) (by norm_num)
      _ = (m : ℝ) ^ (1 / 2 : ℝ) * ((A.card : ℝ) ^ (1 / 2 : ℝ) * (A.card : ℝ) ^ 2) := by
            rw [← mul_sum, hsum_card]; ring
      _ = (m : ℝ) ^ (1 / 2 : ℝ) * (A.card : ℝ) ^ (5 / 2 : ℝ) := by
            rw [rpow_half_mul_sq_eq_five_halves (Nat.cast_nonneg A.card)]
  have hmax_le : (max M (min m A.card) : ℝ) * (A.card : ℝ) ^ 2 ≤
      (M : ℝ) * (A.card : ℝ) ^ 2 + (m : ℝ) ^ (1 / 2 : ℝ) * (A.card : ℝ) ^ (5 / 2 : ℝ) := by
    have hadd : (max M (min m A.card) : ℝ) ≤ (M : ℝ) + min (m : ℝ) (A.card : ℝ) :=
      max_le (le_add_of_nonneg_right (le_min (Nat.cast_nonneg m) (Nat.cast_nonneg A.card)))
        (le_add_of_nonneg_left (Nat.cast_nonneg M))
    have hmul := mul_le_mul_of_nonneg_right hadd (sq_nonneg (A.card : ℝ))
    rw [add_mul] at hmul
    exact hmul.trans (add_le_add_right
      (min_mul_sq_le_rpow_half_mul_five_halves (Nat.cast_nonneg m) (Nat.cast_nonneg A.card)) _)
  have htot := (sum_le_sum fun C _ ↦ hK₀ F p A M m C hM hm hp).trans_eq
    (by rw [← mul_sum, sum_add_distrib, ← mul_sum, hsum_card])
  have hM0 : (0 : ℝ) ≤ (M : ℝ) * (A.card : ℝ) ^ 2 := by positivity
  exact htot.trans <|
    (mul_le_mul_of_nonneg_left (add_le_add hsum32 hmax_le) hK₀pos.le).trans (by nlinarith)

/-- Main affine-group energy bound in geometric form: if a finite set `A ⊆ F ≃ᵃ[F] F` has at most
`M` points on any `1`-dimensional affine line and at most `m` points on any vertical line (with
`m * |A| ≤ p^2` when `p ≠ 0`), then `max E(A) E*(A) ≤ K * (m^(1/2) |A|^(5/2) + M |A|^2)`. -/
theorem exists_const_max_affineEnergy_prodEnergy_le :
    ∃ K : ℝ, 0 < K ∧
      ∀ (F : Type u) [Field F] (p : ℕ) [CharP F p]
        (A : Finset (F ≃ᵃ[F] F)) (M m : ℕ),
        (∀ ℓ : AffineSubspace F (F × F), Module.finrank F ℓ.direction = 1 →
          AffineSubspace.pointLineIncidences (A.map toPoint) {ℓ} ≤ M) →
        (∀ c : F, AffineSubspace.pointLineIncidences (A.map toPoint)
          {verticalLine c} ≤ m) →
        (p ≠ 0 → m * A.card ≤ p ^ 2) →
        (max (affineEnergy A) (prodEnergy A) : ℝ) ≤
          K * ((m : ℝ) ^ (1 / 2 : ℝ) * (A.card : ℝ) ^ (5 / 2 : ℝ) +
            (M : ℝ) * (A.card : ℝ) ^ 2) := by
  obtain ⟨K, hKpos, hK⟩ := exists_const_max_affineEnergy_prodEnergy_le_of_nonVertical_vertical.{u}
  exact ⟨K, hKpos, fun F _ p _ A M m hM hm hp ↦
    hK F p A M m (fun s b ↦ hM _ (finrank_direction_nonVerticalLine s b)) hm hp⟩

/-- Main affine-group energy bound in algebraic coset form: at most `M` elements in any left
maximal-torus coset and at most `m` elements in any unipotent coset (with `m * |A| ≤ p^2` when
`p ≠ 0`). -/
theorem exists_const_max_affineEnergy_prodEnergy_le_of_coset :
    ∃ K : ℝ, 0 < K ∧
      ∀ (F : Type u) [Field F] (p : ℕ) [CharP F p]
        (A : Finset (F ≃ᵃ[F] F)) (M m : ℕ),
        (∀ (g : F ≃ᵃ[F] F) (x : F),
          {a | a ∈ A ∧ a ∈ g • (maximalTorus x : Set _)}.ncard ≤ M) →
        (∀ g : F ≃ᵃ[F] F,
          {a | a ∈ A ∧ a ∈ g • (unipotentSubgroup F : Set _)}.ncard ≤ m) →
        (p ≠ 0 → m * A.card ≤ p ^ 2) →
        (max (affineEnergy A) (prodEnergy A) : ℝ) ≤
          K * ((m : ℝ) ^ (1 / 2 : ℝ) * (A.card : ℝ) ^ (5 / 2 : ℝ) +
            (M : ℝ) * (A.card : ℝ) ^ 2) := by
  obtain ⟨K, hKpos, hK⟩ := exists_const_max_affineEnergy_prodEnergy_le_of_nonVertical_vertical.{u}
  exact ⟨K, hKpos, fun F _ p _ A M m hM hm hp ↦ hK F p A M m
    ((forall_pointLineIncidences_nonVerticalLine_le_iff_leftTorus A M).mpr hM)
    ((forall_pointLineIncidences_verticalLine_le_iff A m).mpr hm) hp⟩

/-- Characteristic-zero specialization of the main affine-group energy bound. -/
theorem exists_const_max_affineEnergy_prodEnergy_le_charZero :
    ∃ K : ℝ, 0 < K ∧
      ∀ (F : Type u) [Field F] [CharZero F]
        (A : Finset (F ≃ᵃ[F] F)) (M m : ℕ),
        (∀ ℓ : AffineSubspace F (F × F), Module.finrank F ℓ.direction = 1 →
          AffineSubspace.pointLineIncidences (A.map toPoint) {ℓ} ≤ M) →
        (∀ c : F, AffineSubspace.pointLineIncidences (A.map toPoint)
          {verticalLine c} ≤ m) →
        (max (affineEnergy A) (prodEnergy A) : ℝ) ≤
          K * ((m : ℝ) ^ (1 / 2 : ℝ) * (A.card : ℝ) ^ (5 / 2 : ℝ) +
            (M : ℝ) * (A.card : ℝ) ^ 2) := by
  obtain ⟨K, hKpos, hK⟩ := exists_const_max_affineEnergy_prodEnergy_le.{u}
  exact ⟨K, hKpos, fun F _ _ A M m hM hm ↦ hK F 0 A M m hM hm (fun h ↦ absurd rfl h)⟩

/-- Prime-field (`ZMod p`) specialization of the main affine-group energy bound. -/
theorem exists_const_max_affineEnergy_prodEnergy_le_zmod :
    ∃ K : ℝ, 0 < K ∧
      ∀ (p : ℕ) [Fact p.Prime]
        (A : Finset (ZMod p ≃ᵃ[ZMod p] ZMod p)) (M m : ℕ),
        (∀ ℓ : AffineSubspace (ZMod p) (ZMod p × ZMod p),
          Module.finrank (ZMod p) ℓ.direction = 1 →
          AffineSubspace.pointLineIncidences (A.map toPoint) {ℓ} ≤ M) →
        (∀ c : ZMod p, AffineSubspace.pointLineIncidences (A.map toPoint)
          {verticalLine c} ≤ m) →
        m * A.card ≤ p ^ 2 →
        (max (affineEnergy A) (prodEnergy A) : ℝ) ≤
          K * ((m : ℝ) ^ (1 / 2 : ℝ) * (A.card : ℝ) ^ (5 / 2 : ℝ) +
            (M : ℝ) * (A.card : ℝ) ^ 2) := by
  obtain ⟨K, hKpos, hK⟩ := exists_const_max_affineEnergy_prodEnergy_le.{0}
  exact ⟨K, hKpos, fun p _ A M m hM hm hp ↦ hK (ZMod p) p A M m hM hm (fun _ ↦ hp)⟩

end MainEnergyBound

/-! ### 3. Cartesian Product Threshold -/

section CartesianGrid

open Finset

variable {F : Type*} [Field F]

/-- The finite Cartesian product `C × D` embedded into `F ≃ᵃ[F] F` via
`(a, b) ↦ (x ↦ a * x + b)`. -/
def affineCartesian (C : Finset Fˣ) (D : Finset F) : Finset (F ≃ᵃ[F] F) :=
  (C ×ˢ D).map (coordEquiv F).symm.toEmbedding

/-- Explicit definition of `affineCartesian`. -/
theorem affineCartesian_def (C : Finset Fˣ) (D : Finset F) :
    affineCartesian C D = (C ×ˢ D).map (coordEquiv F).symm.toEmbedding := by rfl

@[simp, grind =]
theorem mem_affineCartesian_iff {C : Finset Fˣ} {D : Finset F} {g : F ≃ᵃ[F] F} :
    g ∈ affineCartesian C D ↔ slope g ∈ C ∧ intercept g ∈ D := by
  rw [affineCartesian_def, mem_map]
  refine ⟨fun ⟨⟨a, b⟩, hab, h⟩ ↦ by subst h; simpa using mem_product.mp hab,
    fun ⟨hs, hi⟩ ↦ ⟨(slope g, intercept g), mem_product.mpr ⟨hs, hi⟩,
      by simp⟩⟩

@[simp, grind =]
theorem card_affineCartesian (C : Finset Fˣ) (D : Finset F) :
    (affineCartesian C D).card = C.card * D.card := by
  rw [affineCartesian_def, card_map, card_product]

/-- Every vertical line meets `affineCartesian C D` in at most `D.card` points. -/
theorem pointLineIncidences_affineCartesian_verticalLine_le (C : Finset Fˣ) (D : Finset F)
    (c : F) :
    AffineSubspace.pointLineIncidences ((affineCartesian C D).map toPoint)
      {verticalLine c} ≤ D.card := by
  classical
  rw [AffineSubspace.pointLineIncidences_singleton_right, filter_map, card_map]
  refine card_le_card_of_injOn intercept
    (fun g hg ↦ (mem_affineCartesian_iff.mp (mem_filter.mp hg).1).2) fun g₁ hg₁ g₂ hg₂ hi ↦ ?_
  simp only [mem_coe, mem_filter, Function.comp_apply, mem_verticalLine_iff,
    toPoint_apply] at hg₁ hg₂
  exact ext_slope_intercept (Units.ext (hg₁.2.trans hg₂.2.symm)) hi

/-- Every non-vertical line meets `affineCartesian C D` in at most `C.card` points. -/
theorem pointLineIncidences_affineCartesian_nonVerticalLine_le (C : Finset Fˣ) (D : Finset F)
    (s b : F) :
    AffineSubspace.pointLineIncidences ((affineCartesian C D).map toPoint)
      {nonVerticalLine s b} ≤ C.card := by
  classical
  rw [AffineSubspace.pointLineIncidences_singleton_right, filter_map, card_map]
  refine card_le_card_of_injOn slope
    (fun g hg ↦ (mem_affineCartesian_iff.mp (mem_filter.mp hg).1).1) fun g₁ hg₁ g₂ hg₂ hs ↦ ?_
  simp only [mem_coe, mem_filter, Function.comp_apply, mem_nonVerticalLine_iff,
    toPoint_apply] at hg₁ hg₂
  exact ext_slope_intercept hs (by rw [hg₁.2, hg₂.2, hs])

end CartesianGrid

section CartesianGridThreshold

open Finset

universe u

/-- Affine energy bound on a Cartesian product `affineCartesian C D` over an arbitrary field `F`
of characteristic `p` (`p = 0` or `|D| * (|C| * |D|) ≤ p^2`). -/
theorem exists_const_affineEnergy_cartesian_le :
    ∃ K : ℝ, 0 < K ∧
      ∀ (F : Type u) [Field F] (p : ℕ) [CharP F p] (C : Finset Fˣ) (D : Finset F),
        (p ≠ 0 → D.card * (C.card * D.card) ≤ p ^ 2) →
        (max (affineEnergy (affineCartesian C D)) (prodEnergy (affineCartesian C D)) : ℝ) ≤
          K * ((C.card : ℝ) ^ (5 / 2 : ℝ) * (D.card : ℝ) ^ 3 +
            (max C.card D.card : ℝ) * (C.card : ℝ) ^ 2 * (D.card : ℝ) ^ 2) := by
  obtain ⟨K, hKpos, hK⟩ := exists_const_max_affineEnergy_prodEnergy_le_of_nonVertical_vertical.{u}
  refine ⟨K, hKpos, fun F _ p _ C D hp ↦ ?_⟩
  have hbound := hK F p (affineCartesian C D) (max C.card D.card) D.card
    (fun s b ↦ (pointLineIncidences_affineCartesian_nonVerticalLine_le C D s b).trans
      (le_max_left _ _))
    (pointLineIncidences_affineCartesian_verticalLine_le C D)
    (by simpa [card_affineCartesian] using hp)
  have hD3 : (D.card : ℝ) ^ (1 / 2 : ℝ) * (D.card : ℝ) ^ (5 / 2 : ℝ) = (D.card : ℝ) ^ 3 := by
    rw [← Real.rpow_add' (Nat.cast_nonneg D.card) (by norm_num : (1 / 2 : ℝ) + 5 / 2 ≠ 0)]; norm_num
  have hterm1 : (D.card : ℝ) ^ (1 / 2 : ℝ) * ((affineCartesian C D).card : ℝ) ^ (5 / 2 : ℝ) =
      (C.card : ℝ) ^ (5 / 2 : ℝ) * (D.card : ℝ) ^ 3 := by
    rw [card_affineCartesian, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg C.card) (Nat.cast_nonneg D.card), ← hD3]; ring
  have hterm2 : ((max C.card D.card : ℕ) : ℝ) * ((affineCartesian C D).card : ℝ) ^ 2 =
      (max C.card D.card : ℝ) * (C.card : ℝ) ^ 2 * (D.card : ℝ) ^ 2 := by
    rw [card_affineCartesian, Nat.cast_max, Nat.cast_mul]; ring
  simpa only [hterm1, hterm2] using hbound

/-- Threshold Cartesian-product energy bound (`δ = 0`) when `|C| ≤ |D|` (and
`|D| * (|C| * |D|) ≤ p^2` when `p ≠ 0`). -/
theorem exists_const_affineEnergy_cartesian_le_of_card_le :
    ∃ K : ℝ, 0 < K ∧
      ∀ (F : Type u) [Field F] (p : ℕ) [CharP F p] (C : Finset Fˣ) (D : Finset F),
        C.card ≤ D.card →
        (p ≠ 0 → D.card * (C.card * D.card) ≤ p ^ 2) →
        (max (affineEnergy (affineCartesian C D)) (prodEnergy (affineCartesian C D)) : ℝ) ≤
          K * ((C.card : ℝ) ^ (5 / 2 : ℝ) * (D.card : ℝ) ^ 3) := by
  obtain ⟨K₀, hK₀pos, hK₀⟩ := exists_const_affineEnergy_cartesian_le.{u}
  refine ⟨2 * K₀, by positivity, fun F _ p _ C D hCD hp ↦ ?_⟩
  have hCsq : (C.card : ℝ) ^ 2 ≤ (C.card : ℝ) ^ (5 / 2 : ℝ) := by
    rcases Nat.eq_zero_or_pos C.card with h0 | hpos
    · rw [h0]; norm_num
    · rw [← Real.rpow_natCast (C.card : ℝ) 2]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hpos) (by norm_num)
  have hdom : (max C.card D.card : ℝ) * (C.card : ℝ) ^ 2 * (D.card : ℝ) ^ 2 ≤
      (C.card : ℝ) ^ (5 / 2 : ℝ) * (D.card : ℝ) ^ 3 := by
    rw [max_eq_right (Nat.cast_le.mpr hCD)]
    simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using
      mul_le_mul_of_nonneg_right hCsq (pow_nonneg (Nat.cast_nonneg D.card) 3)
  exact (hK₀ F p C D hp).trans <|
    (mul_le_mul_of_nonneg_left (add_le_add_right hdom _) hK₀pos.le).trans_eq (by ring)

end CartesianGridThreshold

/-! ### 4. Product/Ratio-Set Growth and Large-Coset Dichotomy -/

section GrowthCorollary

open Finset

universe u

private lemma inv_two_mul_min_le_of_div_le {K m M A S : ℝ}
    (hK : 0 < K) (hm : 0 < m) (hM : 0 < M) (hA : 0 < A) (hS : 0 < S)
    (hdiv : A ^ 4 / S ≤ K * (m ^ (1 / 2 : ℝ) * A ^ (5 / 2 : ℝ) + M * A ^ 2)) :
    (2 * K)⁻¹ * min (m ^ (-(1 / 2 : ℝ)) * A ^ (3 / 2 : ℝ)) (M ^ (-1 : ℝ) * A ^ 2) ≤ S := by
  set X : ℝ := m ^ (1 / 2 : ℝ) * A ^ (5 / 2 : ℝ)
  set Y : ℝ := M * A ^ 2
  have hmul : A ^ 4 ≤ S * (K * (X + Y)) := ((div_le_iff₀ hS).mp hdiv).trans_eq (mul_comm _ _)
  rcases le_total X Y with hXY | hYX
  · have hstep : A ^ 4 ≤ S * (2 * K * Y) :=
      hmul.trans (mul_le_mul_of_nonneg_left (by nlinarith) hS.le)
    have hprod : (2 * K)⁻¹ * (M ^ (-1 : ℝ) * A ^ 2) * (2 * K * Y) = A ^ 4 := by
      rw [Real.rpow_neg_one]; dsimp only [Y]; field_simp [hK.ne', hM.ne']
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans
      (le_of_mul_le_mul_right (hprod.symm ▸ hstep) (by positivity))
  · have hstep : A ^ 4 ≤ S * (2 * K * X) :=
      hmul.trans (mul_le_mul_of_nonneg_left (by nlinarith) hS.le)
    have hm1 : m ^ (-(1 / 2 : ℝ)) * m ^ (1 / 2 : ℝ) = 1 := by rw [← Real.rpow_add hm]; norm_num
    have hA4 : A ^ (3 / 2 : ℝ) * A ^ (5 / 2 : ℝ) = A ^ 4 := by rw [← Real.rpow_add hA]; norm_num
    have hprod : (2 * K)⁻¹ * (m ^ (-(1 / 2 : ℝ)) * A ^ (3 / 2 : ℝ)) * (2 * K * X) = A ^ 4 := by
      dsimp only [X]
      calc
        _ = ((2 * K)⁻¹ * (2 * K)) * (m ^ (-(1 / 2 : ℝ)) * m ^ (1 / 2 : ℝ)) *
              (A ^ (3 / 2 : ℝ) * A ^ (5 / 2 : ℝ)) := by ring
        _ = A ^ 4 := by rw [inv_mul_cancel₀ (by positivity), hm1, hA4]; ring
    exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans
      (le_of_mul_le_mul_right (hprod.symm ▸ hstep) (by positivity))

private lemma one_le_ncard_self_smul_subgroup {G : Type*} [Group G] (H : Subgroup G)
    {A : Finset G} {a : G} (ha : a ∈ A) :
    1 ≤ {b : G | b ∈ A ∧ b ∈ a • (H : Set G)}.ncard :=
  (Set.ncard_pos (A.finite_toSet.subset (t := {b : G | b ∈ A ∧ b ∈ a • (H : Set G)})
    fun _ hb ↦ hb.1)).mpr ⟨a, ha, 1, H.one_mem, mul_one a⟩

/-- Product- and ratio-set growth lower bound in `min` form over any field `F` of characteristic
`p`: if `A ⊆ F ≃ᵃ[F] F` has at most `M` elements in any left torus coset and at most `m` elements
in any unipotent coset (with `m * |A| ≤ p^2` when `p ≠ 0`), then
`c * min (m ^ (-1/2) * |A| ^ (3/2)) (M ^ (-1) * |A| ^ 2) ≤ min |A A| |A⁻¹ A|`. -/
theorem exists_const_min_ncard_mul_inv_mul_ge_of_charP :
    ∃ c : ℝ, 0 < c ∧
      ∀ (F : Type u) [Field F] (p : ℕ) [CharP F p]
        (A : Finset (F ≃ᵃ[F] F)) (M m : ℕ),
        (∀ (g : F ≃ᵃ[F] F) (x : F),
          {a | a ∈ A ∧ a ∈ g • (maximalTorus x : Set _)}.ncard ≤ M) →
        (∀ g : F ≃ᵃ[F] F,
          {a | a ∈ A ∧ a ∈ g • (unipotentSubgroup F : Set _)}.ncard ≤ m) →
        (p ≠ 0 → m * A.card ≤ p ^ 2) →
        c * min ((m : ℝ) ^ (-(1 / 2 : ℝ)) * (A.card : ℝ) ^ (3 / 2 : ℝ))
              ((M : ℝ) ^ (-1 : ℝ) * (A.card : ℝ) ^ 2) ≤
          min ((((A : Set (F ≃ᵃ[F] F)) * (A : Set (F ≃ᵃ[F] F))).ncard : ℕ) : ℝ)
              ((((A : Set (F ≃ᵃ[F] F))⁻¹ * (A : Set (F ≃ᵃ[F] F))).ncard : ℕ) : ℝ) := by
  obtain ⟨K, hKpos, hK⟩ := exists_const_max_affineEnergy_prodEnergy_le_of_coset.{u}
  refine ⟨(2 * K)⁻¹, by positivity, fun F _ p _ A M m hM hm hp ↦ ?_⟩
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp [Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
  · have ⟨a₀, ha₀⟩ := hA
    have hm_pos : (0 : ℝ) < (m : ℝ) := by
      exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one
        ((one_le_ncard_self_smul_subgroup (unipotentSubgroup F) ha₀).trans (hm a₀))
    have hM_pos : (0 : ℝ) < (M : ℝ) := by
      exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one
        ((one_le_ncard_self_smul_subgroup (maximalTorus (0 : F)) ha₀).trans (hM a₀ 0))
    have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
    have hE := hK F p A M m hM hm hp
    exact le_min
      (inv_two_mul_min_le_of_div_le hKpos hm_pos hM_pos hA_pos
        (Nat.cast_pos.mpr (ncard_mul_self_pos hA))
        ((div_ncard_mul_le_prodEnergy A).trans ((le_max_right _ _).trans hE)))
      (inv_two_mul_min_le_of_div_le hKpos hm_pos hM_pos hA_pos
        (Nat.cast_pos.mpr (ncard_inv_mul_pos hA))
        ((div_ncard_inv_mul_le_affineEnergy A).trans ((le_max_left _ _).trans hE)))

/-- Prime-field (`ZMod p`) product- and ratio-set growth lower bound in `min` form:
`c * min (m ^ (-1/2) * |A| ^ (3/2)) (M ^ (-1) * |A| ^ 2) ≤ min |A * A| |A⁻¹ * A|`. -/
theorem exists_const_min_card_mul_inv_mul_ge_zmod :
    ∃ c : ℝ, 0 < c ∧
      ∀ (p : ℕ) [Fact p.Prime]
        (A : Finset (ZMod p ≃ᵃ[ZMod p] ZMod p)) (M m : ℕ),
        (∀ (g : ZMod p ≃ᵃ[ZMod p] ZMod p) (x : ZMod p),
          {a | a ∈ A ∧ a ∈ g • (maximalTorus x : Set _)}.ncard ≤ M) →
        (∀ g : ZMod p ≃ᵃ[ZMod p] ZMod p,
          {a | a ∈ A ∧ a ∈ g • (unipotentSubgroup (ZMod p) : Set _)}.ncard ≤ m) →
        m * A.card ≤ p ^ 2 →
        c * min ((m : ℝ) ^ (-(1 / 2 : ℝ)) * (A.card : ℝ) ^ (3 / 2 : ℝ))
              ((M : ℝ) ^ (-1 : ℝ) * (A.card : ℝ) ^ 2) ≤
          min (((A * A).card : ℕ) : ℝ) (((A⁻¹ * A).card : ℕ) : ℝ) := by
  obtain ⟨c, hcpos, hc⟩ := exists_const_min_ncard_mul_inv_mul_ge_of_charP.{0}
  refine ⟨c, hcpos, fun p _ A M m hM hm hp ↦ ?_⟩
  have hmul : ((A : Set (ZMod p ≃ᵃ[ZMod p] ZMod p)) * (A : Set _)).ncard = (A * A).card := by
    rw [← coe_mul, Set.ncard_coe_finset]
  have hinv : ((A : Set (ZMod p ≃ᵃ[ZMod p] ZMod p))⁻¹ * (A : Set _)).ncard = (A⁻¹ * A).card := by
    rw [← coe_inv, ← coe_mul, Set.ncard_coe_finset]
  simpa only [hmul, hinv] using hc (ZMod p) p A M m hM hm (fun _ ↦ hp)

private lemma exists_max_unipotent_coset {F : Type*} [Field F]
    {A : Finset (F ≃ᵃ[F] F)} (hA : A.Nonempty) :
    ∃ g₀ : F ≃ᵃ[F] F, ∀ g : F ≃ᵃ[F] F,
      {a | a ∈ A ∧ a ∈ g • (unipotentSubgroup F : Set _)}.ncard ≤
      {a | a ∈ A ∧ a ∈ g₀ • (unipotentSubgroup F : Set _)}.ncard := by
  classical
  let uSize : (F ≃ᵃ[F] F) → ℕ := fun g ↦
    {a | a ∈ A ∧ a ∈ g • (unipotentSubgroup F : Set _)}.ncard
  obtain ⟨g₀, _, hg₀⟩ := exists_max_image A uSize hA
  refine ⟨g₀, fun g ↦ ?_⟩
  by_cases hne : ({a | a ∈ A ∧ a ∈ g • (unipotentSubgroup F : Set _)}).Nonempty
  · obtain ⟨a₀, ha₀A, ha₀C⟩ := hne
    rw [smul_unipotentSubgroup_eq_preimage_verticalLine] at ha₀C
    simp only [Set.mem_preimage, SetLike.mem_coe, mem_verticalLine_iff, toPoint_apply] at ha₀C
    have heq : g • (unipotentSubgroup F : Set (F ≃ᵃ[F] F)) =
        a₀ • (unipotentSubgroup F : Set (F ≃ᵃ[F] F)) := by
      rw [smul_unipotentSubgroup_eq_preimage_verticalLine,
        smul_unipotentSubgroup_eq_preimage_verticalLine, ha₀C]
    simpa only [heq] using hg₀ a₀ ha₀A
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]; exact Nat.zero_le _

private lemma exists_max_leftTorus_coset {F : Type*} [Field F]
    {A : Finset (F ≃ᵃ[F] F)} (hA : A.Nonempty) :
    ∃ (g₁ : F ≃ᵃ[F] F) (x₁ : F), ∀ (g : F ≃ᵃ[F] F) (x : F),
      {a | a ∈ A ∧ a ∈ g • (maximalTorus x : Set _)}.ncard ≤
      {a | a ∈ A ∧ a ∈ g₁ • (maximalTorus x₁ : Set _)}.ncard := by
  classical
  let tSize : (F ≃ᵃ[F] F) × F → ℕ := fun gx ↦
    {a | a ∈ A ∧ a ∈ gx.1 • (maximalTorus gx.2 : Set _)}.ncard
  let cand : Finset ((F ≃ᵃ[F] F) × F) := A.image (fun g ↦ (g, (0 : F))) ∪
    (A ×ˢ A).image (fun p ↦ (p.1, (intercept p.2 - intercept p.1) /
      ((slope p.1 : F) - (slope p.2 : F))))
  have ⟨a₀, ha₀⟩ := hA
  obtain ⟨⟨g₁, x₁⟩, _, hmax⟩ :=
    exists_max_image cand tSize ⟨(a₀, 0), mem_union_left _ (mem_image_of_mem _ ha₀)⟩
  refine ⟨g₁, x₁, fun g x ↦ ?_⟩
  let S : Set (F ≃ᵃ[F] F) := {a | a ∈ A ∧ a ∈ g • (maximalTorus x : Set _)}
  by_cases hle1 : S.ncard ≤ 1
  · exact hle1.trans
      ((one_le_ncard_self_smul_subgroup (maximalTorus (0 : F)) ha₀).trans
        (hmax (a₀, 0) (mem_union_left _ (mem_image_of_mem _ ha₀))))
  · obtain ⟨a₁, ha₁, a₂, ha₂, hne⟩ :=
      (Set.one_lt_ncard (A.finite_toSet.subset (t := S) fun _ ha ↦ ha.1)).mp (lt_of_not_ge hle1)
    have hpt : ∀ a ∈ S, a x = g x := fun a ha ↦ by
      have hm := ha.2
      rw [smul_maximalTorus_eq_preimage_nonVerticalLine] at hm
      simp only [Set.mem_preimage, SetLike.mem_coe, mem_nonVerticalLine_iff,
        toPoint_apply] at hm
      rw [apply_eq_slope_mul_add_intercept a x,
        apply_eq_slope_mul_add_intercept g x]; linear_combination hm
    have ha₁_eq := hpt a₁ ha₁
    have ha12 : a₁ x = a₂ x := ha₁_eq.trans (hpt a₂ ha₂).symm
    rw [apply_eq_slope_mul_add_intercept a₁ x,
      apply_eq_slope_mul_add_intercept a₂ x] at ha12
    have hdiff_ne : (slope a₁ : F) - (slope a₂ : F) ≠ 0 := fun h0 ↦ by
      have hsl : slope a₁ = slope a₂ := Units.ext (sub_eq_zero.mp h0)
      rw [hsl] at ha12; exact hne (ext_slope_intercept hsl (add_left_cancel ha12))
    have hx_eq : x = (intercept a₂ - intercept a₁) /
        ((slope a₁ : F) - (slope a₂ : F)) := by
      field_simp [hdiff_ne]; linear_combination ha12
    have hcoset_eq : g • (maximalTorus x : Set (F ≃ᵃ[F] F)) =
        a₁ • (maximalTorus x : Set (F ≃ᵃ[F] F)) := by
      rw [smul_maximalTorus_eq_preimage_nonVerticalLine,
        smul_maximalTorus_eq_preimage_nonVerticalLine,
        ← apply_eq_slope_mul_add_intercept g x,
        ← apply_eq_slope_mul_add_intercept a₁ x, ha₁_eq]
    have hmem : (a₁, x) ∈ cand := mem_union_right _
      (mem_image.mpr ⟨(a₁, a₂), mem_product.mpr ⟨ha₁.1, ha₂.1⟩, Prod.ext rfl hx_eq.symm⟩)
    simpa only [tSize, hcoset_eq] using hmax (a₁, x) hmem

/-- Small-doubling dichotomy over any field `F` of characteristic `p`: if `|A A| ≤ K * |A|` with
`0 < K` and every unipotent coset meets `A` in at most `m` elements (`m * |A| ≤ p^2` when `p ≠ 0`),
then either some unipotent coset contains at least `c * |A| / K^2` elements of `A`, or some left
torus coset contains at least `c * |A| / K` elements of `A`. -/
theorem exists_const_large_coset_of_ncard_mul_le_of_charP :
    ∃ c : ℝ, 0 < c ∧
      ∀ (F : Type u) [Field F] (p : ℕ) [CharP F p]
        (A : Finset (F ≃ᵃ[F] F)) (m : ℕ) (K : ℝ),
        0 < K →
        ((((A : Set (F ≃ᵃ[F] F)) * (A : Set (F ≃ᵃ[F] F))).ncard : ℕ) : ℝ) ≤ K * (A.card : ℝ) →
        (∀ g : F ≃ᵃ[F] F,
          {a | a ∈ A ∧ a ∈ g • (unipotentSubgroup F : Set _)}.ncard ≤ m) →
        (p ≠ 0 → m * A.card ≤ p ^ 2) →
        (∃ g : F ≃ᵃ[F] F,
          c * (A.card : ℝ) / K ^ 2 ≤
            ({a | a ∈ A ∧ a ∈ g • (unipotentSubgroup F : Set _)}.ncard : ℝ)) ∨
        (∃ (g : F ≃ᵃ[F] F) (x : F),
          c * (A.card : ℝ) / K ≤
            ({a | a ∈ A ∧ a ∈ g • (maximalTorus x : Set _)}.ncard : ℝ)) := by
  obtain ⟨c₀, hc₀pos, hc₀⟩ := exists_const_min_ncard_mul_inv_mul_ge_of_charP.{u}
  refine ⟨min (c₀ ^ 2) c₀, lt_min (sq_pos_of_pos hc₀pos) hc₀pos,
    fun F _ p _ A m K hKpos hAA hm hp ↦ ?_⟩
  rcases A.eq_empty_or_nonempty with rfl | hA
  · exact Or.inl ⟨1, by simp⟩
  · have ⟨a₀, ha₀⟩ := hA
    obtain ⟨g₀, hg₀⟩ := exists_max_unipotent_coset hA
    obtain ⟨g₁, x₁, hg₁⟩ := exists_max_leftTorus_coset hA
    let m₀ : ℕ := {a | a ∈ A ∧ a ∈ g₀ • (unipotentSubgroup F : Set _)}.ncard
    let M₀ : ℕ := {a | a ∈ A ∧ a ∈ g₁ • (maximalTorus x₁ : Set _)}.ncard
    have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := by
      exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one
        ((one_le_ncard_self_smul_subgroup (unipotentSubgroup F) ha₀).trans (hg₀ a₀))
    have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := by
      exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one
        ((one_le_ncard_self_smul_subgroup (maximalTorus (0 : F)) ha₀).trans (hg₁ a₀ 0))
    have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
    have hgrowth : c₀ * min ((m₀ : ℝ) ^ (-(1 / 2 : ℝ)) * (A.card : ℝ) ^ (3 / 2 : ℝ))
          ((M₀ : ℝ) ^ (-1 : ℝ) * (A.card : ℝ) ^ 2) ≤ K * (A.card : ℝ) :=
      (hc₀ F p A M₀ m₀ hg₁ hg₀ fun hpne ↦
        (Nat.mul_le_mul_right A.card (hm g₀)).trans (hp hpne)).trans ((min_le_left _ _).trans hAA)
    rcases le_total ((m₀ : ℝ) ^ (-(1 / 2 : ℝ)) * (A.card : ℝ) ^ (3 / 2 : ℝ))
        ((M₀ : ℝ) ^ (-1 : ℝ) * (A.card : ℝ) ^ 2) with hbr | hbr
    · rw [min_eq_left hbr] at hgrowth
      refine Or.inl ⟨g₀, ?_⟩
      change min (c₀ ^ 2) c₀ * (A.card : ℝ) / K ^ 2 ≤ (m₀ : ℝ)
      have hm₀_cancel : (m₀ : ℝ) ^ (-(1 / 2 : ℝ)) * (m₀ : ℝ) ^ (1 / 2 : ℝ) = 1 := by
        rw [← Real.rpow_add hm₀_pos]; norm_num
      have hstep1 : c₀ * (A.card : ℝ) ^ (3 / 2 : ℝ) ≤
          K * (A.card : ℝ) * (m₀ : ℝ) ^ (1 / 2 : ℝ) := by
        have h := mul_le_mul_of_nonneg_right hgrowth (Real.rpow_nonneg hm₀_pos.le (1 / 2 : ℝ))
        have hEq : c₀ * ((m₀ : ℝ) ^ (-(1 / 2 : ℝ)) * (A.card : ℝ) ^ (3 / 2 : ℝ)) *
            (m₀ : ℝ) ^ (1 / 2 : ℝ) = c₀ * (A.card : ℝ) ^ (3 / 2 : ℝ) := by
          calc
            _ = c₀ * ((m₀ : ℝ) ^ (-(1 / 2 : ℝ)) * (m₀ : ℝ) ^ (1 / 2 : ℝ)) *
                  (A.card : ℝ) ^ (3 / 2 : ℝ) := by ring
            _ = c₀ * (A.card : ℝ) ^ (3 / 2 : ℝ) := by rw [hm₀_cancel, mul_one]
        rwa [hEq] at h
      rw [rpow_three_halves_eq_half_mul_self hA_pos.le] at hstep1
      have hstep2 : c₀ * (A.card : ℝ) ^ (1 / 2 : ℝ) ≤ K * (m₀ : ℝ) ^ (1 / 2 : ℝ) :=
        le_of_mul_le_mul_right (by linarith) hA_pos
      have hsq : (c₀ * (A.card : ℝ) ^ (1 / 2 : ℝ)) ^ 2 ≤ (K * (m₀ : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
        nlinarith [show (0 : ℝ) ≤ c₀ * (A.card : ℝ) ^ (1 / 2 : ℝ) by positivity]
      have hA_sq : ((A.card : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (A.card : ℝ) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hA_pos.le]; norm_num
      have hm₀_sq : ((m₀ : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (m₀ : ℝ) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hm₀_pos.le]; norm_num
      rw [mul_pow, mul_pow, hA_sq, hm₀_sq] at hsq
      exact (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_left _ _) hA_pos.le) (sq_nonneg K)).trans
        ((div_le_iff₀ (sq_pos_of_pos hKpos)).mpr (by linarith))
    · rw [min_eq_right hbr, Real.rpow_neg_one] at hgrowth
      refine Or.inr ⟨g₁, x₁, ?_⟩
      change min (c₀ ^ 2) c₀ * (A.card : ℝ) / K ≤ (M₀ : ℝ)
      have hstep : c₀ * (A.card : ℝ) ^ 2 ≤ K * (A.card : ℝ) * (M₀ : ℝ) := by
        have h := mul_le_mul_of_nonneg_right hgrowth hM₀_pos.le
        have hc : c₀ * ((M₀ : ℝ)⁻¹ * (A.card : ℝ) ^ 2) * (M₀ : ℝ) = c₀ * (A.card : ℝ) ^ 2 := by
          field_simp [hM₀_pos.ne']
        rwa [hc] at h
      have hlin : c₀ * (A.card : ℝ) ≤ K * (M₀ : ℝ) := le_of_mul_le_mul_right (by linarith) hA_pos
      exact (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_right _ _) hA_pos.le) hKpos.le).trans
        ((div_le_iff₀ hKpos).mpr (by linarith))

/-- Prime-field (`ZMod p`) small-doubling dichotomy in inequality form (`|A * A| ≤ K * |A|`):
either some unipotent coset meets `A` in `≥ c * |A| / K^2` elements or some left torus coset meets
`A` in `≥ c * |A| / K` elements. -/
theorem exists_const_large_coset_of_card_mul_le_zmod :
    ∃ c : ℝ, 0 < c ∧
      ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p ≃ᵃ[ZMod p] ZMod p)) (m : ℕ) (K : ℝ),
        0 < K → ((A * A).card : ℝ) ≤ K * (A.card : ℝ) →
        (∀ g : ZMod p ≃ᵃ[ZMod p] ZMod p,
          {a | a ∈ A ∧ a ∈ g • (unipotentSubgroup (ZMod p) : Set _)}.ncard ≤ m) →
        m * A.card ≤ p ^ 2 →
        (∃ g : ZMod p ≃ᵃ[ZMod p] ZMod p,
          c * (A.card : ℝ) / K ^ 2 ≤
            ({a | a ∈ A ∧ a ∈ g • (unipotentSubgroup (ZMod p) : Set _)}.ncard : ℝ)) ∨
        (∃ (g : ZMod p ≃ᵃ[ZMod p] ZMod p) (x : ZMod p),
          c * (A.card : ℝ) / K ≤
            ({a | a ∈ A ∧ a ∈ g • (maximalTorus x : Set _)}.ncard : ℝ)) := by
  obtain ⟨c, hcpos, hc⟩ := exists_const_large_coset_of_ncard_mul_le_of_charP.{0}
  refine ⟨c, hcpos, fun p _ A m K hKpos hAA hm hp ↦ ?_⟩
  have hmul : ((A : Set (ZMod p ≃ᵃ[ZMod p] ZMod p)) * (A : Set _)).ncard = (A * A).card := by
    rw [← coe_mul, Set.ncard_coe_finset]
  exact hc (ZMod p) p A m K hKpos (by simpa only [hmul] using hAA) hm (fun _ ↦ hp)

/-- Prime-field (`ZMod p`) small-doubling dichotomy in exact equality form (`|A * A| = K * |A|`):
either some unipotent coset meets `A` in `≥ c * |A| / K^2` elements or some left torus coset meets
`A` in `≥ c * |A| / K` elements. -/
theorem exists_const_large_coset_of_card_mul_eq_zmod :
    ∃ c : ℝ, 0 < c ∧
      ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p ≃ᵃ[ZMod p] ZMod p)) (m : ℕ) (K : ℝ),
        0 < K → ((A * A).card : ℝ) = K * (A.card : ℝ) →
        (∀ g : ZMod p ≃ᵃ[ZMod p] ZMod p,
          {a | a ∈ A ∧ a ∈ g • (unipotentSubgroup (ZMod p) : Set _)}.ncard ≤ m) →
        m * A.card ≤ p ^ 2 →
        (∃ g : ZMod p ≃ᵃ[ZMod p] ZMod p,
          c * (A.card : ℝ) / K ^ 2 ≤
            ({a | a ∈ A ∧ a ∈ g • (unipotentSubgroup (ZMod p) : Set _)}.ncard : ℝ)) ∨
        (∃ (g : ZMod p ≃ᵃ[ZMod p] ZMod p) (x : ZMod p),
          c * (A.card : ℝ) / K ≤
            ({a | a ∈ A ∧ a ∈ g • (maximalTorus x : Set _)}.ncard : ℝ)) := by
  obtain ⟨c, hcpos, hc⟩ := exists_const_large_coset_of_card_mul_le_zmod
  exact ⟨c, hcpos, fun p _ A m K hKpos hAA hm hp ↦ hc p A m K hKpos hAA.le hm hp⟩

end GrowthCorollary

/-! ### 5. Intended-Domain Non-Vacuity Witnesses -/

section Witnesses

open Finset

private lemma quadruple_field_geometry {F : Type*} [Field F] [DecidableEq F] (h2 : (2 : F) ≠ 0) :
    let u₂ : Fˣ := Units.mk0 (2 : F) h2
    let A : Finset (F ≃ᵃ[F] F) :=
      {ofSlopeIntercept 1 0, ofSlopeIntercept 1 1,
       ofSlopeIntercept u₂ 0, ofSlopeIntercept u₂ 2}
    A.card = 4 ∧ (∃ g ∈ A, ∃ h ∈ A, g * h ≠ h * g) ∧
      (∀ ℓ : AffineSubspace F (F × F), Module.finrank F ℓ.direction = 1 →
        AffineSubspace.pointLineIncidences (A.map toPoint) {ℓ} ≤ 2) ∧
      (∀ c : F, AffineSubspace.pointLineIncidences (A.map toPoint)
        {verticalLine c} ≤ 2) ∧
      AffineSubspace.pointLineIncidences (A.map toPoint)
        {nonVerticalLine 0 0} = 2 ∧
      AffineSubspace.pointLineIncidences (A.map toPoint)
        {verticalLine 1} = 2 ∧
      (A * A).image toPoint =
        image₂ (fun g h ↦ toPoint (g * h)) A A ∧
      (A⁻¹ * A).image toPoint =
        image₂ (fun g h ↦ toPoint (g⁻¹ * h)) A A := by
  classical
  intro u₂ A
  have h12 : (1 : F) ≠ 2 := fun h ↦ one_ne_zero (by linear_combination -h)
  have h01 : (0 : F) ≠ 1 := zero_ne_one
  have h02 : (0 : F) ≠ 2 := h2.symm
  have hpts : A.map toPoint = {((1 : F), (0 : F)), (1, 1), (2, 0), (2, 2)} := by
    ext p; simp [A, u₂]
  have hcard : A.card = 4 := by rw [← card_map toPoint, hpts]; simp [h12, h01, h02]
  have hnonab : ∃ g ∈ A, ∃ h ∈ A, g * h ≠ h * g :=
    ⟨ofSlopeIntercept 1 1, by simp [A], ofSlopeIntercept u₂ 0, by simp [A],
      fun heq ↦ h12 (by simpa [u₂] using congrArg intercept heq)⟩
  have hnv : ∀ s b : F, AffineSubspace.pointLineIncidences (A.map toPoint)
      {nonVerticalLine s b} ≤ 2 := fun s b ↦ by
    rw [AffineSubspace.pointLineIncidences_singleton_right, hpts]
    refine (card_le_card_of_injOn Prod.fst (t := ({(1 : F), 2} : Finset F)) ?_ ?_).trans card_le_two
    · intro ⟨x, y⟩ hp
      simp only [mem_coe, mem_filter, mem_insert, mem_singleton, Prod.mk.injEq] at hp ⊢
      rcases hp.1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
    · intro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ hx
      simp only [mem_coe, mem_filter, mem_nonVerticalLine_iff] at hp₁ hp₂
      dsimp at hx; subst hx; exact Prod.ext rfl (hp₁.2.trans hp₂.2.symm)
  have hv : ∀ c : F, AffineSubspace.pointLineIncidences (A.map toPoint)
      {verticalLine c} ≤ 2 := fun c ↦ by
    rw [AffineSubspace.pointLineIncidences_singleton_right, hpts]
    by_cases hc1 : c = 1
    · refine (card_le_card (t := ({((1 : F), (0 : F)), (1, 1)} : Finset (F × F))) ?_).trans
        card_le_two
      intro ⟨x, y⟩ hp
      simp only [mem_filter, mem_insert, mem_singleton, mem_verticalLine_iff,
        Prod.mk.injEq, hc1] at hp ⊢
      rcases hp with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hx⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd hx.symm h12
      · exact absurd hx.symm h12
    · refine (card_le_card (t := ({((2 : F), (0 : F)), (2, 2)} : Finset (F × F))) ?_).trans
        card_le_two
      intro ⟨x, y⟩ hp
      simp only [mem_filter, mem_insert, mem_singleton, mem_verticalLine_iff,
        Prod.mk.injEq] at hp ⊢
      rcases hp with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hx⟩
      · exact absurd hx.symm hc1
      · exact absurd hx.symm hc1
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
  have hlines : ∀ ℓ : AffineSubspace F (F × F), Module.finrank F ℓ.direction = 1 →
      AffineSubspace.pointLineIncidences (A.map toPoint) {ℓ} ≤ 2 := fun ℓ hℓ ↦ by
    rcases eq_verticalLine_or_nonVerticalLine_of_finrank_eq_one hℓ with
      ⟨c, rfl⟩ | ⟨s, b, rfl⟩
    · exact hv c
    · exact hnv s b
  have hnv_att : AffineSubspace.pointLineIncidences (A.map toPoint)
      {nonVerticalLine 0 0} = 2 := by
    refine le_antisymm (hnv 0 0) ?_
    rw [AffineSubspace.pointLineIncidences_singleton_right, hpts]
    have hsub : ({((1 : F), (0 : F)), (2, 0)} : Finset (F × F)) ⊆
        ({((1 : F), (0 : F)), (1, 1), (2, 0), (2, 2)} : Finset (F × F)).filter
          (fun p ↦ p ∈ nonVerticalLine (0 : F) 0) := by
      intro p hp; simp only [mem_insert, mem_singleton] at hp; rcases hp with rfl | rfl <;> simp
    exact (card_pair fun h ↦ h12 (Prod.mk.inj h).1).symm.trans_le (card_le_card hsub)
  have hv_att : AffineSubspace.pointLineIncidences (A.map toPoint)
      {verticalLine 1} = 2 := by
    refine le_antisymm (hv 1) ?_
    rw [AffineSubspace.pointLineIncidences_singleton_right, hpts]
    have hsub : ({((1 : F), (0 : F)), (1, 1)} : Finset (F × F)) ⊆
        ({((1 : F), (0 : F)), (1, 1), (2, 0), (2, 2)} : Finset (F × F)).filter
          (fun p ↦ p ∈ verticalLine (1 : F)) := by
      intro p hp; simp only [mem_insert, mem_singleton] at hp; rcases hp with rfl | rfl <;> simp
    exact (card_pair fun h ↦ h01 (Prod.mk.inj h).2).symm.trans_le (card_le_card hsub)
  have hAA_img : (A * A).image toPoint =
      image₂ (fun g h ↦ toPoint (g * h)) A A := by ext p; simp [mem_mul, mem_image₂]
  have hinvA_img : (A⁻¹ * A).image toPoint =
      image₂ (fun g h ↦ toPoint (g⁻¹ * h)) A A := by
    ext p; simp only [mem_image, mem_mul, mem_inv', mem_image₂]
    exact ⟨fun ⟨_, ⟨g', hg', h, hh, rfl⟩, hp⟩ ↦ ⟨g'⁻¹, hg', h, hh, by simpa using hp⟩,
      fun ⟨g, hg, h, hh, hp⟩ ↦ ⟨g⁻¹ * h, ⟨g⁻¹, by simpa using hg, h, hh, rfl⟩, hp⟩⟩
  exact ⟨hcard, hnonab, hlines, hv, hnv_att, hv_att, hAA_img, hinvA_img⟩

/-- Concrete non-vacuity witness on `ℚ ≃ᵃ[ℚ] ℚ`: the non-abelian, non-collinear 4-element set
`A = {x, x + 1, 2x, 2x + 2}` satisfies all geometric and coset-theoretic hypotheses simultaneously
with exact parameters `M = 2`, `m = 2`, `|A| = 4`, `E*(A) = 26`, `E(A) = 32`, `|A * A| = 12`, and
`|A⁻¹ * A| = 11`. -/
theorem quadruple_rat_affineEnergy_witness :
    let u₂ : ℚˣ := Units.mk0 2 two_ne_zero
    let A : Finset (ℚ ≃ᵃ[ℚ] ℚ) :=
      {ofSlopeIntercept 1 0, ofSlopeIntercept 1 1,
       ofSlopeIntercept u₂ 0, ofSlopeIntercept u₂ 2}
    A.card = 4 ∧ (∃ g ∈ A, ∃ h ∈ A, g * h ≠ h * g) ∧
      prodEnergy A = 26 ∧ affineEnergy A = 32 ∧ (A * A).card = 12 ∧ (A⁻¹ * A).card = 11 ∧
      (∀ ℓ : AffineSubspace ℚ (ℚ × ℚ), Module.finrank ℚ ℓ.direction = 1 →
        AffineSubspace.pointLineIncidences (A.map toPoint) {ℓ} ≤ 2) ∧
      (∀ c : ℚ, AffineSubspace.pointLineIncidences (A.map toPoint)
        {verticalLine c} ≤ 2) ∧
      AffineSubspace.pointLineIncidences (A.map toPoint)
        {nonVerticalLine 0 0} = 2 ∧
      AffineSubspace.pointLineIncidences (A.map toPoint)
        {verticalLine 1} = 2 := by
  intro u₂ A
  obtain ⟨hcard, hnonab, hlines, hv, hnv_att, hv_att, hAA_img, hinvA_img⟩ :=
    quadruple_field_geometry (F := ℚ) two_ne_zero
  obtain ⟨_, hprod, haff, _⟩ := card_prodEnergy_affineEnergy_quadruple_rat
  have hAA : (A * A).card = 12 := by
    rw [← card_image_of_injective (A * A) toPoint.injective, hAA_img]
    simp only [image₂_insert_left, image₂_singleton_left, image_insert, image_singleton,
      insert_union, singleton_union, card_insert_eq_ite, card_singleton, mem_insert, mem_singleton,
      Prod.mk.injEq, toPoint_apply, slope_mul, intercept_mul,
      slope_ofSlopeIntercept, intercept_ofSlopeIntercept,
      Units.val_mul, Units.val_one, Units.val_mk0]
    norm_num
  have hinvA : (A⁻¹ * A).card = 11 := by
    rw [← card_image_of_injective (A⁻¹ * A) toPoint.injective, hinvA_img]
    simp only [image₂_insert_left, image₂_singleton_left, image_insert, image_singleton,
      insert_union, singleton_union, card_insert_eq_ite, card_singleton, mem_insert, mem_singleton,
      Prod.mk.injEq, toPoint_apply, slope_inv_mul,
      intercept_inv_mul, slope_ofSlopeIntercept,
      intercept_ofSlopeIntercept, Units.val_mul, Units.val_inv_eq_inv_val,
      Units.val_one, Units.val_mk0]
    norm_num
  exact ⟨hcard, hnonab, hprod, haff, hAA, hinvA, hlines, hv, hnv_att, hv_att⟩

/-- Concrete prime-field non-vacuity witness on `ZMod 7 ≃ᵃ[ZMod 7] ZMod 7`: the non-abelian,
non-collinear 4-element set `A = {x, x + 1, 2x, 2x + 2}` satisfies all hypotheses of the
prime-field energy and growth theorems simultaneously (`2 * |A| = 8 ≤ 7^2`, exact `M = 2`,
`m = 2`, `|A * A| = 12 = 3 * |A|`, `|A⁻¹ * A| = 11`). -/
theorem exists_affineEnergy_witness_zmod7 :
    ∃ (p : ℕ) (hp : Fact p.Prime),
      have := hp
      ∃ A : Finset (ZMod p ≃ᵃ[ZMod p] ZMod p),
        p = 7 ∧ A.card = 4 ∧ (∃ g ∈ A, ∃ h ∈ A, g * h ≠ h * g) ∧
        2 * A.card ≤ p ^ 2 ∧ (A * A).card = 12 ∧ ((A * A).card : ℝ) = 3 * (A.card : ℝ) ∧
        (A⁻¹ * A).card = 11 ∧
        (∀ ℓ : AffineSubspace (ZMod p) (ZMod p × ZMod p),
          Module.finrank (ZMod p) ℓ.direction = 1 →
          AffineSubspace.pointLineIncidences (A.map toPoint) {ℓ} ≤ 2) ∧
        (∀ (g : ZMod p ≃ᵃ[ZMod p] ZMod p) (x : ZMod p),
          {a | a ∈ A ∧ a ∈ g • (maximalTorus x : Set _)}.ncard ≤ 2) ∧
        (∀ g : ZMod p ≃ᵃ[ZMod p] ZMod p,
          {a | a ∈ A ∧ a ∈ g • (unipotentSubgroup (ZMod p) : Set _)}.ncard ≤ 2) ∧
        {a | a ∈ A ∧ a ∈ (1 : ZMod p ≃ᵃ[ZMod p] ZMod p) •
          (maximalTorus (0 : ZMod p) : Set _)}.ncard = 2 ∧
        {a | a ∈ A ∧ a ∈ (1 : ZMod p ≃ᵃ[ZMod p] ZMod p) •
          (unipotentSubgroup (ZMod p) : Set _)}.ncard = 2 := by
  have h2 : (2 : ZMod 7) ≠ 0 := by decide
  have h24 : (2 : ZMod 7) * 4 = 1 := by decide
  have hsub1 : (0 : ZMod 7) - 1 = 6 := by decide
  have hsub2 : (0 : ZMod 7) - 2 = 5 := by decide
  have hsub12 : (1 : ZMod 7) - 2 = 6 := by decide
  have hsub21 : (2 : ZMod 7) - 1 = 1 := by decide
  have hp7 : Fact (Nat.Prime 7) := ⟨by decide⟩
  let u₂ : (ZMod 7)ˣ := Units.mk0 (2 : ZMod 7) h2
  let A : Finset (ZMod 7 ≃ᵃ[ZMod 7] ZMod 7) :=
    {ofSlopeIntercept 1 0, ofSlopeIntercept 1 1,
     ofSlopeIntercept u₂ 0, ofSlopeIntercept u₂ 2}
  obtain ⟨hcard, hnonab, hlines, hv, hnv_att, hv_att, hAA_img, hinvA_img⟩ :=
    quadruple_field_geometry (F := ZMod 7) h2
  have hAA : (A * A).card = 12 := by
    rw [← card_image_of_injective (A * A) toPoint.injective, hAA_img]
    simp only [image₂_insert_left, image₂_singleton_left, image_insert, image_singleton,
      insert_union, singleton_union, card_insert_eq_ite, card_singleton, mem_insert, mem_singleton,
      Prod.mk.injEq, toPoint_apply, slope_mul, intercept_mul,
      slope_ofSlopeIntercept, intercept_ofSlopeIntercept,
      Units.val_mul, Units.val_one, Units.val_mk0, ← (ZMod.val_injective 7).eq_iff,
      ZMod.val_add, ZMod.val_mul, ZMod.val_ofNat, ZMod.val_one_eq_one_mod, ZMod.val_zero]
    norm_num
  have hinvA : (A⁻¹ * A).card = 11 := by
    have h2inv : (2 : ZMod 7)⁻¹ = 4 := inv_eq_of_mul_eq_one_right h24
    rw [← card_image_of_injective (A⁻¹ * A) toPoint.injective, hinvA_img]
    simp only [image₂_insert_left, image₂_singleton_left, image_insert, image_singleton,
      insert_union, singleton_union, card_insert_eq_ite, card_singleton, mem_insert, mem_singleton,
      Prod.mk.injEq, toPoint_apply, slope_inv_mul,
      intercept_inv_mul, slope_ofSlopeIntercept,
      intercept_ofSlopeIntercept, Units.val_mul, Units.val_inv_eq_inv_val,
      Units.val_one, Units.val_mk0, inv_one, div_eq_mul_inv, h2inv, sub_self, sub_zero,
      hsub1, hsub2, hsub12, hsub21, ← (ZMod.val_injective 7).eq_iff,
      ZMod.val_mul, ZMod.val_ofNat, ZMod.val_one_eq_one_mod, ZMod.val_zero]
    norm_num
  refine ⟨7, hp7, A, rfl, hcard, hnonab, by rw [hcard]; decide, hAA,
    by rw [hAA, hcard]; norm_num, hinvA, hlines,
    (forall_pointLineIncidences_nonVerticalLine_le_iff_leftTorus A 2).mp fun s b ↦
      hlines _ (finrank_direction_nonVerticalLine s b),
    (forall_pointLineIncidences_verticalLine_le_iff A 2).mp hv, ?_, ?_⟩
  · rw [ncard_mem_smul_maximalTorus_eq_pointLineIncidences]
    simpa only [slope_one, intercept_one, Units.val_one, neg_zero,
      mul_zero, add_zero] using hnv_att
  · rw [ncard_mem_smul_unipotentSubgroup_eq_pointLineIncidences]
    simpa only [slope_one, Units.val_one] using hv_att

end Witnesses

end Papers.arxiv_1911_03401

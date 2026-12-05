module

public import PaperLib.Combinatorics.PlanarIncidence.SzemerediTrotter
public import PaperLib.Combinatorics.PointPlaneIncidence.AffineIncidence
public import Papers.arxiv_1911_03401.CosetGeometry

import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Tactic.Positivity

/-!
# Slope-Product Fiber Decomposition and Point–Plane Incidence Reduction

Formalizes the slope-product fiber decomposition, point–plane incidence reduction, fixed-fiber
energy bound, and prime-field asymptotic point–plane incidence bound from Section 3 of
Giorgis Petridis, Oliver Roche-Newton, Misha Rudnev, and Audie Warren, *An Energy Bound in the
Affine Group* (`main.tex`).

## Main declarations

- **Slope-product fibers `𝒞_C` and energy decomposition `Q_C`**:
  - `slopeProdFibers`, `affineFiber`, `slopeProdSupport`: slope-product fibers
    `𝒞_C = {(g, v) ∈ A × B | slope g * slope v = C}` and their support of product slopes, with
    `_def`, `slopeProdFibers_eq_filter`, and `@[simp, grind =]` membership lemmas.
  - `sum_card_slopeProdFibers`, `sum_card_affineFiber`: `L¹` fiber-sum identities
    `∑ C, |𝒞_C| = |A| |B|` and `∑ C, |𝒞_C| = |A|²`.
  - `card_slopeProdFibers_le`, `card_affineFiber_le`: `L^∞` fiber-size bounds `|𝒞_C| ≤ m |B|` and
    `|𝒞_C| ≤ m |A|` from vertical-line multiplicity `m`.
  - `leftInvQuadruplesAt`, `leftInvEnergyAt`, `affineQuadruplesAt`, `affineEnergyAt`,
    `leftInvEnergy_eq_sum_leftInvEnergyAt`, `affineEnergy_eq_sum_affineEnergyAt`: exact
    decomposition `E(A, B) = ∑_C Q_C(A, B)` and `E(A) = ∑_C Q_C(A)`.
- **Point–plane incidence reduction and 3D collinearity multiplicity**:
  - `inv_mul_eq_inv_mul_iff_slope_and_plane`: algebraic reduction of `g⁻¹ * h = u⁻¹ * v` into
    slope-product equality and affine 3D point–plane incidence.
  - `fiberPointMap`, `fiberPlaneMap`, `injOn_fiberPointMap_slopeProdFibers`,
    `injOn_fiberPlaneMap_slopeProdFibers`: injective point and plane embeddings on each
    slope-product fiber `𝒞_C`.
  - `leftInvEnergyAt_eq_affinePlaneIncidences`, `affineEnergyAt_eq_affinePlaneIncidences`,
    `affineEnergyAt_eq_hyperplaneIncidences`: exact identification of `Q_C` with affine and
    projective 3D point–plane incidences.
  - `affineMaxCollinear_fiberPointMap_le_of_nonVertical_vertical`,
    `affineMaxCollinear_fiberPointMap_le`: 3D collinearity multiplicity bounds for the fiber point
    cloud `P_C` in terms of planar line multiplicities of `A`.
- **Fixed-fiber energy bounds**:
  - `exists_const_affineEnergyAt_le`, `exists_const_affineEnergyAt_le_of_nonVertical_vertical`:
    uniform fixed-fiber bounds `Q_C ≪ |𝒞_C|^(3/2) + M |𝒞_C|` over arbitrary fields
    (characteristic `0` or positive characteristic `p` with `m |A| ≤ p²`).
- **Prime-field asymptotic point–plane incidence bound**:
  - `exists_const_hyperplaneIncidences_sub_div_le_zmod`: unconditional asymptotic prime-field
    bound `I(P, Q) - |Q| |P| / p ≪ |Q| √|P| + k |Q|` for `#P ≤ #Q` in `ℙ³(ZMod p)`, combining
    Rudnev's theorem (`#P ≤ p²`) with exact second-moment variance over all planes of
    `ℙ³(ZMod p)` (`#P > p²`).
- **Non-vacuity witness**:
  - `quadruple_rat_fiber_energy_witness`: explicit witness on `ℚ ≃ᵃ[ℚ] ℚ` verifying non-vacuity of
    `affineFiber`, `affineEnergyAt`, and planar line-multiplicity bounds `M = 2`, `m = 2`.

## Source correspondence

- `main.tex`, Section 3 (lines 254–355):
  -  (lines 260–277): `leftInvEnergy_eq_sum_leftInvEnergyAt`,
    `affineEnergy_eq_sum_affineEnergyAt`.
  - ,  (lines 295–305): `inv_mul_eq_inv_mul_iff_slope_and_plane`,
    `fiberPointMap`, `fiberPlaneMap`, `injOn_fiberPointMap_slopeProdFibers`,
    `injOn_fiberPlaneMap_slopeProdFibers`, `leftInvEnergyAt_eq_affinePlaneIncidences`,
    `affineEnergyAt_eq_affinePlaneIncidences`, `affineEnergyAt_eq_hyperplaneIncidences`.
  -  (line 314): `exists_const_hyperplaneIncidences_sub_div_le_zmod`.
  - 3D collinearity multiplicity argument (lines 317–320):
    `affineMaxCollinear_fiberPointMap_le_of_nonVertical_vertical`,
    `affineMaxCollinear_fiberPointMap_le`.
  -  (line 325): `card_slopeProdFibers_le`, `card_affineFiber_le`.
  -  (lines 288–331): `exists_const_affineEnergyAt_le`,
    `exists_const_affineEnergyAt_le_of_nonVertical_vertical`.
  - `L¹` fiber identity (line 340): `sum_card_slopeProdFibers`, `sum_card_affineFiber`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1911_03401

open scoped Finset LinearAlgebra.Projectivization

/-! ### 1. Slope-Product Fibers `𝒞_C` and Energy Decomposition `Q_C` -/

section SlopeProdFibers

open Finset

variable {F : Type*} [Field F]

/-- The slope-product fiber `𝒞_C(A, B) = {(g, v) ∈ A × B | slope g * slope v = C}` for a unit
`C : Fˣ`. Defined without `[DecidableEq]` via classical decidability. -/
noncomputable def slopeProdFibers (A B : Finset (F ≃ᵃ[F] F)) (C : Fˣ) :
    Finset ((F ≃ᵃ[F] F) × (F ≃ᵃ[F] F)) :=
  @Finset.filter _ (fun p : (F ≃ᵃ[F] F) × (F ≃ᵃ[F] F) ↦
    slope p.1 * slope p.2 = C) (Classical.decPred _) (A ×ˢ B)

/-- Explicit definition of `slopeProdFibers`. -/
theorem slopeProdFibers_def (A B : Finset (F ≃ᵃ[F] F)) (C : Fˣ) :
    slopeProdFibers A B C =
      @Finset.filter _ (fun p : (F ≃ᵃ[F] F) × (F ≃ᵃ[F] F) ↦
        slope p.1 * slope p.2 = C) (Classical.decPred _) (A ×ˢ B) := by rfl

/-- Filter characterization of `slopeProdFibers` under `[DecidableEq F]`. -/
theorem slopeProdFibers_eq_filter [DecidableEq F] (A B : Finset (F ≃ᵃ[F] F)) (C : Fˣ) :
    slopeProdFibers A B C =
      (A ×ˢ B).filter fun p ↦ slope p.1 * slope p.2 = C := by
  rw [slopeProdFibers_def]
  exact Finset.filter_congr_decidable _ _ (Classical.decPred _)

@[simp, grind =]
theorem mem_slopeProdFibers_iff {A B : Finset (F ≃ᵃ[F] F)} {C : Fˣ}
    {p : (F ≃ᵃ[F] F) × (F ≃ᵃ[F] F)} :
    p ∈ slopeProdFibers A B C ↔
      p.1 ∈ A ∧ p.2 ∈ B ∧ slope p.1 * slope p.2 = C := by
  classical
  rw [slopeProdFibers_eq_filter]
  simp [and_assoc]

@[simp, grind =]
theorem slopeProdFibers_empty_left (B : Finset (F ≃ᵃ[F] F)) (C : Fˣ) :
    slopeProdFibers ∅ B C = ∅ := by ext; simp

@[simp, grind =]
theorem slopeProdFibers_empty_right (A : Finset (F ≃ᵃ[F] F)) (C : Fˣ) :
    slopeProdFibers A ∅ C = ∅ := by ext; simp

/-- The symmetric slope-product fiber `𝒞_C(A) = {(g, v) ∈ A × A | slope g * slope v = C}`. -/
noncomputable def affineFiber (A : Finset (F ≃ᵃ[F] F)) (C : Fˣ) :
    Finset ((F ≃ᵃ[F] F) × (F ≃ᵃ[F] F)) :=
  slopeProdFibers A A C

/-- Explicit definition of `affineFiber`. -/
theorem affineFiber_def (A : Finset (F ≃ᵃ[F] F)) (C : Fˣ) :
    affineFiber A C = slopeProdFibers A A C := by rfl

@[simp, grind =]
theorem mem_affineFiber_iff {A : Finset (F ≃ᵃ[F] F)} {C : Fˣ}
    {p : (F ≃ᵃ[F] F) × (F ≃ᵃ[F] F)} :
    p ∈ affineFiber A C ↔
      p.1 ∈ A ∧ p.2 ∈ A ∧ slope p.1 * slope p.2 = C := by
  rw [affineFiber_def]
  exact mem_slopeProdFibers_iff

@[simp, grind =]
theorem affineFiber_empty (C : Fˣ) : affineFiber (∅ : Finset (F ≃ᵃ[F] F)) C = ∅ := by
  rw [affineFiber_def]
  exact slopeProdFibers_empty_left ∅ C

/-- The finite support `{slope g * slope v | (g, v) ∈ A × B}` of slope products realized by
pairs in `A × B`. -/
noncomputable def slopeProdSupport (A B : Finset (F ≃ᵃ[F] F)) : Finset Fˣ := by
  classical
  exact (A ×ˢ B).image fun p ↦ slope p.1 * slope p.2

/-- Explicit definition of `slopeProdSupport` under `[DecidableEq F]`. -/
theorem slopeProdSupport_def [DecidableEq F] (A B : Finset (F ≃ᵃ[F] F)) :
    slopeProdSupport A B =
      (A ×ˢ B).image fun p ↦ slope p.1 * slope p.2 := by
  unfold slopeProdSupport; ext C; simp

@[simp, grind =]
theorem mem_slopeProdSupport_iff {A B : Finset (F ≃ᵃ[F] F)} {C : Fˣ} :
    C ∈ slopeProdSupport A B ↔
      ∃ g ∈ A, ∃ v ∈ B, slope g * slope v = C := by
  classical
  rw [slopeProdSupport_def]
  simp only [mem_image, mem_product, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨ha, hb⟩, h⟩ ↦ ⟨a, ha, b, hb, h⟩, fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a, b, ⟨ha, hb⟩, h⟩⟩

/-- `L¹` fiber-sum identity: the cardinalities of the slope-product fibers `𝒞_C(A, B)` over
`C ∈ slopeProdSupport A B` sum to `|A| |B|`. -/
theorem sum_card_slopeProdFibers (A B : Finset (F ≃ᵃ[F] F)) :
    ∑ C ∈ slopeProdSupport A B, (slopeProdFibers A B C).card = A.card * B.card := by
  classical
  rw [← card_product, ← Finset.card_biUnion]
  · refine congrArg card ?_
    ext p
    simp only [mem_biUnion, mem_slopeProdSupport_iff, mem_slopeProdFibers_iff, mem_product]
    exact ⟨fun ⟨_, _, hp1, hp2, _⟩ ↦ ⟨hp1, hp2⟩,
      fun ⟨hp1, hp2⟩ ↦ ⟨slope p.1 * slope p.2,
        ⟨p.1, hp1, p.2, hp2, rfl⟩, hp1, hp2, rfl⟩⟩
  · intro C₁ _ C₂ _ hne
    change Disjoint (slopeProdFibers A B C₁) (slopeProdFibers A B C₂)
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rw [mem_slopeProdFibers_iff] at hp₁ hp₂
    exact hne (hp₁.2.2.symm.trans hp₂.2.2)

/-- `L¹` fiber-sum identity for `A × A`: `∑ C, |𝒞_C(A)| = |A|²`. -/
theorem sum_card_affineFiber (A : Finset (F ≃ᵃ[F] F)) :
    ∑ C ∈ slopeProdSupport A A, (affineFiber A C).card = A.card ^ 2 := by
  rw [sq]
  simp_rw [affineFiber_def]
  exact sum_card_slopeProdFibers A A

/-- `L^∞` fiber-size bound: if every vertical line in `F × F` contains at most `m` points of
`A.map toPoint`, then every slope-product fiber `𝒞_C(A, B)` has size at most `m * |B|`. -/
theorem card_slopeProdFibers_le {A B : Finset (F ≃ᵃ[F] F)} {m : ℕ} (C : Fˣ)
    (hm : ∀ c : F,
      AffineSubspace.pointLineIncidences (A.map toPoint)
        {verticalLine c} ≤ m) :
    (slopeProdFibers A B C).card ≤ m * B.card := by
  classical
  have hsum :
      (slopeProdFibers A B C).card =
        ∑ v ∈ B, (A.filter fun g ↦ slope g = C * (slope v)⁻¹).card := by
    rw [slopeProdFibers_eq_filter, card_filter, sum_product_right]
    refine sum_congr rfl fun v _ ↦ ?_
    rw [card_filter]
    refine sum_congr rfl fun g _ ↦ ?_
    have hiff :
        slope g * slope v = C ↔
          slope g = C * (slope v)⁻¹ :=
      ⟨fun h ↦ eq_mul_inv_of_mul_eq h, fun h ↦ by rw [h, mul_assoc, inv_mul_cancel, mul_one]⟩
    simp [hiff]
  rw [hsum]
  calc
    ∑ v ∈ B, (A.filter fun g ↦ slope g = C * (slope v)⁻¹).card
        ≤ ∑ _v ∈ B, m := by
      refine sum_le_sum fun v _ ↦ ?_
      let c : F := ((C * (slope v)⁻¹ : Fˣ) : F)
      have hcard_eq :
          (A.filter fun g ↦ slope g = C * (slope v)⁻¹).card =
            AffineSubspace.pointLineIncidences (A.map toPoint)
              {verticalLine c} := by
        rw [AffineSubspace.pointLineIncidences_singleton_right, filter_map, card_map]
        refine congrArg card ?_; ext g; simp [c, Units.ext_iff]
      rw [hcard_eq]; exact hm c
    _ = m * B.card := by rw [sum_const, smul_eq_mul, mul_comm]

/-- Symmetric `L^∞` fiber-size bound: `|𝒞_C(A)| ≤ m * |A|`. -/
theorem card_affineFiber_le {A : Finset (F ≃ᵃ[F] F)} {m : ℕ} (C : Fˣ)
    (hm : ∀ c : F,
      AffineSubspace.pointLineIncidences (A.map toPoint)
        {verticalLine c} ≤ m) :
    (affineFiber A C).card ≤ m * A.card := by
  rw [affineFiber_def]
  exact card_slopeProdFibers_le C hm

/-- The quadruples `((g, h), (u, v)) ∈ leftInvQuadruples A B` with shared slope product
`slope g * slope v = C = slope h * slope u`. -/
noncomputable def leftInvQuadruplesAt (A B : Finset (F ≃ᵃ[F] F)) (C : Fˣ) :
    Finset (((F ≃ᵃ[F] F) × (F ≃ᵃ[F] F)) × ((F ≃ᵃ[F] F) × (F ≃ᵃ[F] F))) :=
  @Finset.filter _ (fun q : ((F ≃ᵃ[F] F) × (F ≃ᵃ[F] F)) × ((F ≃ᵃ[F] F) × (F ≃ᵃ[F] F)) ↦
    slope q.1.1 * slope q.2.2 = C ∧
      slope q.1.2 * slope q.2.1 = C)
    (Classical.decPred _) (leftInvQuadruples A B)

/-- Explicit definition of `leftInvQuadruplesAt`. -/
theorem leftInvQuadruplesAt_def (A B : Finset (F ≃ᵃ[F] F)) (C : Fˣ) :
    leftInvQuadruplesAt A B C =
      @Finset.filter _ (fun q : ((F ≃ᵃ[F] F) × (F ≃ᵃ[F] F)) × ((F ≃ᵃ[F] F) × (F ≃ᵃ[F] F)) ↦
        slope q.1.1 * slope q.2.2 = C ∧
          slope q.1.2 * slope q.2.1 = C)
        (Classical.decPred _) (leftInvQuadruples A B) := by rfl

@[simp, grind =]
theorem mem_leftInvQuadruplesAt_iff {A B : Finset (F ≃ᵃ[F] F)} {C : Fˣ}
    {q : ((F ≃ᵃ[F] F) × (F ≃ᵃ[F] F)) × ((F ≃ᵃ[F] F) × (F ≃ᵃ[F] F))} :
    q ∈ leftInvQuadruplesAt A B C ↔
      q ∈ leftInvQuadruples A B ∧
        slope q.1.1 * slope q.2.2 = C ∧
        slope q.1.2 * slope q.2.1 = C := by
  classical
  rw [leftInvQuadruplesAt_def, Finset.filter_congr_decidable _ _ (Classical.decPred _)]
  simp [and_assoc]

/-- The fixed-slope-product contribution `Q_C(A, B)` to the asymmetric left-inverse energy. -/
noncomputable def leftInvEnergyAt (A B : Finset (F ≃ᵃ[F] F)) (C : Fˣ) : ℕ :=
  (leftInvQuadruplesAt A B C).card

/-- Explicit definition of `leftInvEnergyAt`. -/
theorem leftInvEnergyAt_def (A B : Finset (F ≃ᵃ[F] F)) (C : Fˣ) :
    leftInvEnergyAt A B C = (leftInvQuadruplesAt A B C).card := by rfl

/-- The symmetric quadruples `Q_C(A)` with `slope g * slope v = C = slope h * slope u`. -/
noncomputable def affineQuadruplesAt (A : Finset (F ≃ᵃ[F] F)) (C : Fˣ) :
    Finset (((F ≃ᵃ[F] F) × (F ≃ᵃ[F] F)) × ((F ≃ᵃ[F] F) × (F ≃ᵃ[F] F))) :=
  leftInvQuadruplesAt A A C

/-- Explicit definition of `affineQuadruplesAt`. -/
theorem affineQuadruplesAt_def (A : Finset (F ≃ᵃ[F] F)) (C : Fˣ) :
    affineQuadruplesAt A C = leftInvQuadruplesAt A A C := by rfl

@[simp, grind =]
theorem mem_affineQuadruplesAt_iff {A : Finset (F ≃ᵃ[F] F)} {C : Fˣ}
    {q : ((F ≃ᵃ[F] F) × (F ≃ᵃ[F] F)) × ((F ≃ᵃ[F] F) × (F ≃ᵃ[F] F))} :
    q ∈ affineQuadruplesAt A C ↔
      q ∈ affineQuadruples A ∧
        slope q.1.1 * slope q.2.2 = C ∧
        slope q.1.2 * slope q.2.1 = C := by
  rw [affineQuadruplesAt_def, affineQuadruples_def]
  exact mem_leftInvQuadruplesAt_iff

/-- The fixed-slope-product contribution `Q_C(A) = |{(g, h, u, v) ∈ Q(A) : g₁ v₁ = C = h₁ u₁}|`
to `affineEnergy A`. -/
noncomputable def affineEnergyAt (A : Finset (F ≃ᵃ[F] F)) (C : Fˣ) : ℕ :=
  leftInvEnergyAt A A C

/-- Explicit definition of `affineEnergyAt`. -/
theorem affineEnergyAt_def (A : Finset (F ≃ᵃ[F] F)) (C : Fˣ) :
    affineEnergyAt A C = leftInvEnergyAt A A C := by rfl

/-- Decomposition of asymmetric left-inverse energy across slope-product fibers:
`E(A, B) = ∑ C ∈ slopeProdSupport A B, Q_C(A, B)`. -/
theorem leftInvEnergy_eq_sum_leftInvEnergyAt (A B : Finset (F ≃ᵃ[F] F)) :
    leftInvEnergy A B = ∑ C ∈ slopeProdSupport A B, leftInvEnergyAt A B C := by
  classical
  simp_rw [leftInvEnergy_def, leftInvEnergyAt_def]
  rw [← Finset.card_biUnion]
  · refine congrArg card ?_
    ext q
    simp only [mem_biUnion, mem_slopeProdSupport_iff, mem_leftInvQuadruplesAt_iff]
    refine ⟨fun hq ↦ ?_, fun ⟨_, _, hq, _, _⟩ ↦ hq⟩
    have hq' := mem_leftInvQuadruples_iff.mp hq
    have hsl :
        slope q.1.1 * slope q.2.2 =
          slope q.1.2 * slope q.2.1 := by
      have h := congrArg slope hq'.2.2.2.2
      simp only [slope_mul, slope_inv] at h
      calc
        slope q.1.1 * slope q.2.2
            = slope q.1.1 *
                (slope q.2.1 * ((slope q.2.1)⁻¹ *
                  slope q.2.2)) := by
              rw [← mul_assoc (slope q.2.1), mul_inv_cancel, one_mul]
        _ = slope q.1.1 *
              (slope q.2.1 * ((slope q.1.1)⁻¹ *
                slope q.1.2)) := by rw [← h]
        _ = slope q.1.2 * slope q.2.1 := by
              rw [mul_left_comm (slope q.2.1), ← mul_assoc, mul_inv_cancel, one_mul,
                mul_comm]
    exact ⟨slope q.1.1 * slope q.2.2,
      ⟨q.1.1, hq'.1, q.2.2, hq'.2.2.2.1, rfl⟩, hq, rfl, hsl.symm⟩
  · intro C₁ _ C₂ _ hne
    change Disjoint (leftInvQuadruplesAt A B C₁) (leftInvQuadruplesAt A B C₂)
    rw [Finset.disjoint_left]
    intro q hq₁ hq₂
    rw [mem_leftInvQuadruplesAt_iff] at hq₁ hq₂
    exact hne (hq₁.2.1.symm.trans hq₂.2.1)

/-- Decomposition of affine energy across slope-product fibers:
`E(A) = ∑ C ∈ slopeProdSupport A A, Q_C(A)`. -/
theorem affineEnergy_eq_sum_affineEnergyAt (A : Finset (F ≃ᵃ[F] F)) :
    affineEnergy A = ∑ C ∈ slopeProdSupport A A, affineEnergyAt A C := by
  rw [affineEnergy_def]
  simp_rw [affineEnergyAt_def]
  exact leftInvEnergy_eq_sum_leftInvEnergyAt A A

end SlopeProdFibers

/-! ### 2. Point–Plane Incidence Reduction and 3D Collinearity Multiplicity -/

section PointPlaneReduction

open AffineEquiv

variable {F : Type*} [Field F]

/-- Algebraic equivalence translating `g⁻¹ * h = u⁻¹ * v` in `F ≃ᵃ[F] F` into slope-product
equality `slope g * slope v = slope h * slope u` together with the affine 3D point–plane
incidence equation
`(slope g) * (intercept v) = (intercept u) * (slope g) + (-(slope u)) * (intercept g) +
(slope u) * (intercept h)`. -/
theorem inv_mul_eq_inv_mul_iff_slope_and_plane (g h u v : F ≃ᵃ[F] F) :
    g⁻¹ * h = u⁻¹ * v ↔
      slope g * slope v = slope h * slope u ∧
        (slope g : F) * intercept v =
          intercept u * (slope g : F) + (-(slope u : F)) * intercept g +
            (slope u : F) * intercept h := by
  have hsg : (slope g : F) ≠ 0 := Units.ne_zero (slope g)
  have hsu : (slope u : F) ≠ 0 := Units.ne_zero (slope u)
  constructor
  · intro heq
    have hsl := congrArg slope heq
    have hint := congrArg intercept heq
    rw [slope_inv_mul, slope_inv_mul] at hsl
    rw [intercept_inv_mul, intercept_inv_mul] at hint
    refine ⟨?_, ?_⟩
    · calc
        slope g * slope v = slope g * (slope u * ((slope u)⁻¹ * slope v)) := by
          rw [← mul_assoc (slope u), mul_inv_cancel, one_mul]
        _ = slope g * (slope u * ((slope g)⁻¹ * slope h)) := by rw [← hsl]
        _ = slope h * slope u := by
          rw [mul_left_comm (slope u), ← mul_assoc, mul_inv_cancel, one_mul, mul_comm]
    · field_simp [hsg, hsu] at hint
      linear_combination -hint
  · rintro ⟨hsl, hpl⟩
    apply ext_slope_intercept
    · rw [slope_inv_mul, slope_inv_mul]
      calc
        (slope g)⁻¹ * slope h = (slope g)⁻¹ * ((slope h * slope u) * (slope u)⁻¹) := by
          rw [mul_assoc, mul_inv_cancel, mul_one]
        _ = (slope g)⁻¹ * ((slope g * slope v) * (slope u)⁻¹) := by rw [← hsl]
        _ = (slope u)⁻¹ * slope v := by
          rw [← mul_assoc (slope g)⁻¹, ← mul_assoc (slope g)⁻¹, inv_mul_cancel, one_mul, mul_comm]
    · rw [intercept_inv_mul, intercept_inv_mul]
      field_simp [hsg, hsu]
      linear_combination -hpl

/-- Point map `(g, v) ↦ (slope g, intercept g, slope g * intercept v)` sending a slope-product
fiber `𝒞_C` into affine `3`-space `F × F × F`. -/
def fiberPointMap (p : (F ≃ᵃ[F] F) × (F ≃ᵃ[F] F)) : F × F × F :=
  ((slope p.1 : F), intercept p.1, (slope p.1 : F) * intercept p.2)

/-- Explicit definition of `fiberPointMap`. -/
theorem fiberPointMap_def (p : (F ≃ᵃ[F] F) × (F ≃ᵃ[F] F)) :
    fiberPointMap p = ((slope p.1 : F), intercept p.1, (slope p.1 : F) * intercept p.2) := by rfl

@[simp, grind =]
theorem fiberPointMap_apply (g v : F ≃ᵃ[F] F) :
    fiberPointMap (g, v) = ((slope g : F), intercept g, (slope g : F) * intercept v) := by rfl

/-- Plane map `(u, h) ↦ (intercept u, -slope u, slope u * intercept h)` sending a slope-product
fiber `𝒞_C` to affine planes `z = a * x + b * y + c` in `F × F × F`. -/
def fiberPlaneMap (p : (F ≃ᵃ[F] F) × (F ≃ᵃ[F] F)) : F × F × F :=
  (intercept p.1, -(slope p.1 : F), (slope p.1 : F) * intercept p.2)

/-- Explicit definition of `fiberPlaneMap`. -/
theorem fiberPlaneMap_def (p : (F ≃ᵃ[F] F) × (F ≃ᵃ[F] F)) :
    fiberPlaneMap p = (intercept p.1, -(slope p.1 : F), (slope p.1 : F) * intercept p.2) := by rfl

@[simp, grind =]
theorem fiberPlaneMap_apply (u h : F ≃ᵃ[F] F) :
    fiberPlaneMap (u, h) = (intercept u, -(slope u : F), (slope u : F) * intercept h) := by rfl

/-- On each fixed slope-product fiber `slopeProdFibers A B C`, the point map `fiberPointMap` is
injective. -/
theorem injOn_fiberPointMap_slopeProdFibers (A B : Finset (F ≃ᵃ[F] F)) (C : Fˣ) :
    Set.InjOn (fiberPointMap (F := F)) (slopeProdFibers A B C : Set _) := by
  rintro ⟨g₁, v₁⟩ h₁ ⟨g₂, v₂⟩ h₂ heq
  simp only [Finset.mem_coe, mem_slopeProdFibers_iff] at h₁ h₂
  simp only [fiberPointMap_apply, Prod.mk.injEq] at heq
  obtain ⟨hs, hi, hprod⟩ := heq
  have hg : g₁ = g₂ := ext_slope_intercept (Units.ext hs) hi
  subst hg
  exact Prod.ext rfl (ext_slope_intercept (mul_left_cancel (h₁.2.2.trans h₂.2.2.symm))
    (mul_left_cancel₀ (Units.ne_zero (slope g₁)) hprod))

/-- On each fixed slope-product fiber `slopeProdFibers A B C`, the plane map `fiberPlaneMap` is
injective. -/
theorem injOn_fiberPlaneMap_slopeProdFibers (A B : Finset (F ≃ᵃ[F] F)) (C : Fˣ) :
    Set.InjOn (fiberPlaneMap (F := F)) (slopeProdFibers A B C : Set _) := by
  rintro ⟨u₁, h₁⟩ hm₁ ⟨u₂, h₂⟩ hm₂ heq
  simp only [Finset.mem_coe, mem_slopeProdFibers_iff] at hm₁ hm₂
  simp only [fiberPlaneMap_apply, Prod.mk.injEq] at heq
  obtain ⟨hi, hns, hprod⟩ := heq
  have hu : u₁ = u₂ := ext_slope_intercept (Units.ext (neg_injective hns)) hi
  subst hu
  exact Prod.ext rfl (ext_slope_intercept (mul_left_cancel (hm₁.2.2.trans hm₂.2.2.symm))
    (mul_left_cancel₀ (Units.ne_zero (slope u₁)) hprod))

end PointPlaneReduction

section PointPlaneIdentity

open Finset

variable {F : Type*} [Field F]

/-- Exact affine 3D point–plane incidence identity for `leftInvEnergyAt A B C`:
`Q_C(A, B)` equals `affinePlaneIncidences P_C Q_C` for the point and plane clouds
`P_C = fiberPointMap '' 𝒞_C(A, B)` and `Q_C = fiberPlaneMap '' 𝒞_C(A, B)`. -/
theorem leftInvEnergyAt_eq_affinePlaneIncidences [DecidableEq F]
    (A B : Finset (F ≃ᵃ[F] F)) (C : Fˣ) :
    leftInvEnergyAt A B C =
      Projectivization.affinePlaneIncidences
        ((slopeProdFibers A B C).image fiberPointMap)
        ((slopeProdFibers A B C).image fiberPlaneMap) := by
  rw [leftInvEnergyAt_def, Projectivization.affinePlaneIncidences_eq_card_filter]
  have hinjP := injOn_fiberPointMap_slopeProdFibers A B C
  have hinjQ := injOn_fiberPlaneMap_slopeProdFibers A B C
  refine Finset.card_bij
    (fun q _ ↦ (fiberPointMap (q.1.1, q.2.2),
      fiberPlaneMap (q.2.1, q.1.2)))
    (fun ⟨⟨g, h⟩, ⟨u, v⟩⟩ hq ↦ ?_)
    (fun ⟨⟨g₁, h₁⟩, ⟨u₁, v₁⟩⟩ hq₁ ⟨⟨g₂, h₂⟩, ⟨u₂, v₂⟩⟩ hq₂ heq ↦ ?_)
    (fun ⟨pt, pl⟩ hx ↦ ?_)
  · simp only [mem_leftInvQuadruplesAt_iff, mem_leftInvQuadruples_iff] at hq
    obtain ⟨⟨hg, hh, hu, hv, heq⟩, hgv, hhu⟩ := hq
    have hcond := (inv_mul_eq_inv_mul_iff_slope_and_plane g h u v).mp heq
    rw [mem_filter, mem_product]
    refine ⟨⟨mem_image_of_mem _ (mem_slopeProdFibers_iff.mpr ⟨hg, hv, hgv⟩),
      mem_image_of_mem _ (mem_slopeProdFibers_iff.mpr ⟨hu, hh, by rw [mul_comm]; exact hhu⟩)⟩, ?_⟩
    simpa [fiberPointMap_apply, fiberPlaneMap_apply] using hcond.2
  · simp only [mem_leftInvQuadruplesAt_iff, mem_leftInvQuadruples_iff] at hq₁ hq₂
    simp only [Prod.mk.injEq] at heq
    have hp₁ : (g₁, v₁) ∈ (slopeProdFibers A B C : Set _) :=
      mem_slopeProdFibers_iff.mpr ⟨hq₁.1.1, hq₁.1.2.2.2.1, hq₁.2.1⟩
    have hp₂ : (g₂, v₂) ∈ (slopeProdFibers A B C : Set _) :=
      mem_slopeProdFibers_iff.mpr ⟨hq₂.1.1, hq₂.1.2.2.2.1, hq₂.2.1⟩
    have hq₁' : (u₁, h₁) ∈ (slopeProdFibers A B C : Set _) :=
      mem_slopeProdFibers_iff.mpr ⟨hq₁.1.2.2.1, hq₁.1.2.1, by rw [mul_comm]; exact hq₁.2.2⟩
    have hq₂' : (u₂, h₂) ∈ (slopeProdFibers A B C : Set _) :=
      mem_slopeProdFibers_iff.mpr ⟨hq₂.1.2.2.1, hq₂.1.2.1, by rw [mul_comm]; exact hq₂.2.2⟩
    have hgv := hinjP hp₁ hp₂ heq.1
    have huh := hinjQ hq₁' hq₂' heq.2
    simp only [Prod.mk.injEq] at hgv huh
    rcases hgv with ⟨rfl, rfl⟩; rcases huh with ⟨rfl, rfl⟩; rfl
  · simp only [mem_filter, mem_product, mem_image, mem_slopeProdFibers_iff] at hx
    obtain ⟨⟨⟨⟨g, v⟩, ⟨hg, hv, hgv⟩, rfl⟩, ⟨⟨u, h⟩, ⟨hu, hh, huh⟩, rfl⟩⟩, hinc⟩ := hx
    refine ⟨((g, h), (u, v)), ?_, rfl⟩
    rw [mem_leftInvQuadruplesAt_iff, mem_leftInvQuadruples_iff]
    have hhu : slope h * slope u = C := by rw [mul_comm]; exact huh
    have heq : g⁻¹ * h = u⁻¹ * v :=
      (inv_mul_eq_inv_mul_iff_slope_and_plane g h u v).mpr
        ⟨hgv.trans hhu.symm, by
          simpa [fiberPointMap_apply, fiberPlaneMap_apply] using hinc⟩
    exact ⟨⟨hg, hh, hu, hv, heq⟩, hgv, hhu⟩

/-- Exact affine 3D point–plane incidence identity for `affineEnergyAt A C`. -/
theorem affineEnergyAt_eq_affinePlaneIncidences [DecidableEq F]
    (A : Finset (F ≃ᵃ[F] F)) (C : Fˣ) :
    affineEnergyAt A C =
      Projectivization.affinePlaneIncidences
        ((affineFiber A C).image fiberPointMap)
        ((affineFiber A C).image fiberPlaneMap) := by
  rw [affineEnergyAt_def, affineFiber_def]
  exact leftInvEnergyAt_eq_affinePlaneIncidences A A C

/-- Exact projective 3D point–plane incidence identity for `affineEnergyAt A C` via
`Projectivization.affinePointEmbed` and `Projectivization.affinePlaneEmbed`. -/
theorem affineEnergyAt_eq_hyperplaneIncidences [DecidableEq F]
    (A : Finset (F ≃ᵃ[F] F)) (C : Fˣ) :
    affineEnergyAt A C =
      Projectivization.hyperplaneIncidences
        (((affineFiber A C).image fiberPointMap).map
          (Projectivization.affinePointEmbed F))
        (((affineFiber A C).image fiberPlaneMap).map
          (Projectivization.affinePlaneEmbed F)) := by
  rw [affineEnergyAt_eq_affinePlaneIncidences,
    Projectivization.affinePlaneIncidences_eq_hyperplaneIncidences]

end PointPlaneIdentity

section CollinearityBound

open Projectivization

variable {F : Type*} [Field F]

private lemma card_collinear_vertical_fiber_le [DecidableEq F]
    {A : Finset (F ≃ᵃ[F] F)} {m : ℕ} {C : Fˣ} {L : Finset (F × F × F)} {p₀ d : F × F × F}
    (hp₀ : p₀ ∈ L) (hLsub : L ⊆ (affineFiber A C).image fiberPointMap)
    (hd_eq : ∀ p ∈ L, ∃ r : F, p = (p₀.1 + r * d.1, p₀.2.1 + r * d.2.1, p₀.2.2 + r * d.2.2))
    (hd1 : d.1 = 0) (hd2 : d.2.1 = 0)
    (hm : ∀ c : F, AffineSubspace.pointLineIncidences (A.map toPoint)
      {verticalLine c} ≤ m) :
    L.card ≤ min m A.card := by
  classical
  obtain ⟨⟨g₀, v₀⟩, _, hp₀_eq⟩ := Finset.mem_image.mp (hLsub hp₀)
  have hx₀_eq : p₀.1 = (slope g₀ : F) := by
    simpa [fiberPointMap_apply] using congrArg Prod.fst hp₀_eq.symm
  let c : F := ((C * (slope g₀)⁻¹ : Fˣ) : F)
  have hcard_le :
      L.card ≤ (A.filter fun v ↦ slope v = C * (slope g₀)⁻¹).card := by
    let f : F × F × F → F ≃ᵃ[F] F := fun p ↦
      if hp : p ∈ L then (Classical.choose (Finset.mem_image.mp (hLsub hp))).2 else g₀
    refine Finset.card_le_card_of_injOn f (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
    · have hpL : p ∈ L := hp
      simp only [Finset.mem_coe, Finset.mem_filter, f, dite_eq_left hpL]
      set q := Classical.choose (Finset.mem_image.mp (hLsub hpL))
      have hq : q ∈ affineFiber A C ∧ fiberPointMap q = p :=
        Classical.choose_spec (Finset.mem_image.mp (hLsub hpL))
      have hq_mem := mem_affineFiber_iff.mp hq.1
      obtain ⟨r, hr⟩ := hd_eq p hpL
      have hp_fst : p.1 = p₀.1 := by rw [hr, hd1, mul_zero, add_zero]
      have hq1_slope : slope q.1 = slope g₀ := Units.ext <| by
        have h1 : (slope q.1 : F) = p.1 := by
          simpa [fiberPointMap_def] using congrArg Prod.fst hq.2
        exact h1.trans (hp_fst.trans hx₀_eq)
      refine ⟨hq_mem.2.1, eq_mul_inv_of_mul_eq ?_⟩
      rw [mul_comm, ← hq1_slope]; exact hq_mem.2.2
    · have hp₁L : p₁ ∈ L := hp₁
      have hp₂L : p₂ ∈ L := hp₂
      simp only [f, dite_eq_left hp₁L, dite_eq_left hp₂L] at heq
      set q₁ := Classical.choose (Finset.mem_image.mp (hLsub hp₁L))
      have hq₁ : q₁ ∈ affineFiber A C ∧ fiberPointMap q₁ = p₁ :=
        Classical.choose_spec (Finset.mem_image.mp (hLsub hp₁L))
      set q₂ := Classical.choose (Finset.mem_image.mp (hLsub hp₂L))
      have hq₂ : q₂ ∈ affineFiber A C ∧ fiberPointMap q₂ = p₂ :=
        Classical.choose_spec (Finset.mem_image.mp (hLsub hp₂L))
      obtain ⟨r₁, hr₁⟩ := hd_eq p₁ hp₁L
      obtain ⟨r₂, hr₂⟩ := hd_eq p₂ hp₂L
      have hp₁_1 : p₁.1 = p₀.1 := by rw [hr₁, hd1, mul_zero, add_zero]
      have hp₁_2 : p₁.2.1 = p₀.2.1 := by rw [hr₁, hd2, mul_zero, add_zero]
      have hp₂_1 : p₂.1 = p₀.1 := by rw [hr₂, hd1, mul_zero, add_zero]
      have hp₂_2 : p₂.2.1 = p₀.2.1 := by rw [hr₂, hd2, mul_zero, add_zero]
      have hq₁_1 : (slope q₁.1 : F) = p₀.1 := by
        have h := congrArg Prod.fst hq₁.2
        exact (by simpa [fiberPointMap_def] using h : _ = p₁.1).trans hp₁_1
      have hq₂_1 : (slope q₂.1 : F) = p₀.1 := by
        have h := congrArg Prod.fst hq₂.2
        exact (by simpa [fiberPointMap_def] using h : _ = p₂.1).trans hp₂_1
      have hq₁_3 : p₁.2.2 = p₀.1 * intercept q₁.2 := by
        have h := congrArg (fun x : F × F × F ↦ x.2.2) hq₁.2.symm
        simpa [fiberPointMap_def, hq₁_1] using h
      have hq₂_3 : p₂.2.2 = p₀.1 * intercept q₂.2 := by
        have h := congrArg (fun x : F × F × F ↦ x.2.2) hq₂.2.symm
        simpa [fiberPointMap_def, hq₂_1] using h
      exact Prod.ext (hp₁_1.trans hp₂_1.symm)
        (Prod.ext (hp₁_2.trans hp₂_2.symm) (by rw [hq₁_3, hq₂_3, heq]))
  have hfilt_le_m :
      (A.filter fun v ↦ slope v = C * (slope g₀)⁻¹).card ≤ m := by
    have hinc :
        (A.filter fun v ↦ slope v = C * (slope g₀)⁻¹).card =
          AffineSubspace.pointLineIncidences (A.map toPoint)
            {verticalLine c} := by
      rw [AffineSubspace.pointLineIncidences_singleton_right, Finset.filter_map, Finset.card_map]
      refine congrArg Finset.card ?_; ext v; simp [c, Units.ext_iff]
    rw [hinc]; exact hm c
  exact hcard_le.trans (le_min hfilt_le_m (Finset.card_filter_le _ _))

/-- 3D collinearity multiplicity bound for the fiber point cloud `P_C = fiberPointMap '' 𝒞_C(A)`
separated by non-vertical (`≤ M`) and vertical (`≤ m`) planar line multiplicities of
`A.map toPoint`. -/
theorem affineMaxCollinear_fiberPointMap_le_of_nonVertical_vertical [DecidableEq F]
    {A : Finset (F ≃ᵃ[F] F)} {M m : ℕ} (C : Fˣ)
    (hM : ∀ s b : F,
      AffineSubspace.pointLineIncidences (A.map toPoint)
        {nonVerticalLine s b} ≤ M)
    (hm : ∀ c : F,
      AffineSubspace.pointLineIncidences (A.map toPoint)
        {verticalLine c} ≤ m) :
    Projectivization.affineMaxCollinear ((affineFiber A C).image fiberPointMap) ≤
      max M (min m A.card) := by
  classical
  refine affineMaxCollinear_le_iff.mpr fun L hLsub hLcol ↦ ?_
  rcases L.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · simp
  obtain ⟨d, hd⟩ := (collinear_iff_of_mem (k := F) (p₀ := p₀) hp₀).mp hLcol
  have hd_eq : ∀ p ∈ L, ∃ r : F, p = (p₀.1 + r * d.1, p₀.2.1 + r * d.2.1, p₀.2.2 + r * d.2.2) := by
    intro p hp
    obtain ⟨r, hr⟩ := hd p hp
    refine ⟨r, hr.trans ?_⟩
    ext <;> simp [vadd_eq_add, add_comm]
  by_cases hproj : d.1 = 0 ∧ d.2.1 = 0
  · exact (card_collinear_vertical_fiber_le hp₀ hLsub hd_eq hproj.1 hproj.2 hm).trans
      (le_max_right _ _)
  · have hproj_inj : Set.InjOn (fun p : F × F × F ↦ (p.1, p.2.1)) (L : Set _) := by
      intro p₁ hp₁ p₂ hp₂ heq
      obtain ⟨r₁, hr₁⟩ := hd_eq p₁ hp₁
      obtain ⟨r₂, hr₂⟩ := hd_eq p₂ hp₂
      simp only [Prod.mk.injEq] at heq
      have h1 : (r₁ - r₂) * d.1 = 0 := by
        have h := heq.1; rw [hr₁, hr₂] at h; linear_combination h
      have h2 : (r₁ - r₂) * d.2.1 = 0 := by
        have h := heq.2; rw [hr₁, hr₂] at h; linear_combination h
      have hr : r₁ = r₂ := by
        by_cases hd1 : d.1 = 0
        · exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right (fun h0 ↦ hproj ⟨hd1, h0⟩))
        · exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hd1)
      rw [hr₁, hr₂, hr]
    have hproj_mem_A : ∀ p ∈ L, (p.1, p.2.1) ∈ A.map toPoint := by
      intro p hp
      obtain ⟨⟨g, v⟩, hgv, hp_eq⟩ := Finset.mem_image.mp (hLsub hp)
      rw [mem_affineFiber_iff] at hgv
      exact Finset.mem_map.mpr ⟨g, hgv.1, by rw [← hp_eq, fiberPointMap_apply, toPoint_apply]⟩
    by_cases hd1 : d.1 = 0
    · have hsub_vert :
          L.image (fun p : F × F × F ↦ (p.1, p.2.1)) ⊆
            (A.map toPoint).filter fun q ↦ q ∈ verticalLine p₀.1 := by
        intro q hq
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        obtain ⟨r, hr⟩ := hd_eq p hp
        refine Finset.mem_filter.mpr ⟨hproj_mem_A p hp, ?_⟩
        rw [mem_verticalLine_iff]; dsimp; rw [hr, hd1, mul_zero, add_zero]
      have hcard_le : L.card ≤ m := by
        rw [← Finset.card_image_of_injOn hproj_inj]
        calc
          (L.image fun p : F × F × F ↦ (p.1, p.2.1)).card
              ≤ ((A.map toPoint).filter
                  fun q ↦ q ∈ verticalLine p₀.1).card :=
                Finset.card_le_card hsub_vert
          _ = AffineSubspace.pointLineIncidences (A.map toPoint)
                {verticalLine p₀.1} := by
                rw [AffineSubspace.pointLineIncidences_singleton_right]
          _ ≤ m := hm p₀.1
      have hcard_le_A : L.card ≤ A.card := by
        rw [← Finset.card_image_of_injOn hproj_inj]
        exact (Finset.card_le_card fun q hq ↦
          (Finset.mem_filter.mp (hsub_vert hq)).1).trans_eq (Finset.card_map _)
      exact (le_min hcard_le hcard_le_A).trans (le_max_right _ _)
    · let s : F := d.2.1 / d.1
      let b : F := p₀.2.1 - s * p₀.1
      have hsub_nv :
          L.image (fun p : F × F × F ↦ (p.1, p.2.1)) ⊆
            (A.map toPoint).filter fun q ↦ q ∈ nonVerticalLine s b := by
        intro q hq
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        obtain ⟨r, hr⟩ := hd_eq p hp
        refine Finset.mem_filter.mpr ⟨hproj_mem_A p hp, ?_⟩
        rw [mem_nonVerticalLine_iff]; dsimp [s, b]; rw [hr]
        field_simp [hd1]; ring
      have hcard_le : L.card ≤ M := by
        rw [← Finset.card_image_of_injOn hproj_inj]
        calc
          (L.image fun p : F × F × F ↦ (p.1, p.2.1)).card
              ≤ ((A.map toPoint).filter
                  fun q ↦ q ∈ nonVerticalLine s b).card :=
                Finset.card_le_card hsub_nv
          _ = AffineSubspace.pointLineIncidences (A.map toPoint)
                {nonVerticalLine s b} := by
                rw [AffineSubspace.pointLineIncidences_singleton_right]
          _ ≤ M := hM s b
      exact hcard_le.trans (le_max_left _ _)

/-- 3D collinearity multiplicity bound for the fiber point cloud `P_C = fiberPointMap '' 𝒞_C(A)`
when every planar affine line contains at most `M` points of `A.map toPoint`. -/
theorem affineMaxCollinear_fiberPointMap_le [DecidableEq F]
    {A : Finset (F ≃ᵃ[F] F)} {M : ℕ} (C : Fˣ)
    (hM : ∀ ℓ : AffineSubspace F (F × F), Module.finrank F ℓ.direction = 1 →
      AffineSubspace.pointLineIncidences (A.map toPoint) {ℓ} ≤ M) :
    Projectivization.affineMaxCollinear ((affineFiber A C).image fiberPointMap) ≤ M :=
  (affineMaxCollinear_fiberPointMap_le_of_nonVertical_vertical C
    (fun s b ↦ hM _ (finrank_direction_nonVerticalLine s b))
    (fun c ↦ hM _ (finrank_direction_verticalLine c))).trans
    (max_le le_rfl (min_le_left _ _))

end CollinearityBound

/-! ### 3. Fixed-Fiber Energy Bounds -/

section FixedFiberBounds

open Finset

universe u

private lemma card_mul_sqrt_eq_rpow_three_halves (n : ℕ) :
    (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) ^ (3 / 2 : ℝ) := by
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [Real.sqrt_eq_rpow]
  nth_rw 1 [← Real.rpow_one (n : ℝ)]
  rw [← Real.rpow_add' hn (by norm_num : (1 : ℝ) + 1 / 2 ≠ 0)]
  norm_num

/-- Uniform fixed-fiber energy bound with separated non-vertical (`≤ M`) and vertical (`≤ m`)
planar line multiplicities: over any field `F` of characteristic `p` (`p = 0` or `p ≠ 0` with
`m * |A| ≤ p²`),
`Q_C(A) ≤ K * (|𝒞_C(A)|^(3/2) + max M (min m |A|) * |𝒞_C(A)|)`. -/
theorem exists_const_affineEnergyAt_le_of_nonVertical_vertical :
    ∃ K : ℝ, 0 < K ∧
      ∀ (F : Type u) [Field F] (p : ℕ) [CharP F p]
        (A : Finset (F ≃ᵃ[F] F)) (M m : ℕ) (C : Fˣ),
        (∀ s b : F, AffineSubspace.pointLineIncidences (A.map toPoint)
          {nonVerticalLine s b} ≤ M) →
        (∀ c : F, AffineSubspace.pointLineIncidences (A.map toPoint)
          {verticalLine c} ≤ m) →
        (p ≠ 0 → m * A.card ≤ p ^ 2) →
        (affineEnergyAt A C : ℝ) ≤
          K * (((affineFiber A C).card : ℝ) ^ (3 / 2 : ℝ) +
            (max M (min m A.card) : ℝ) * ((affineFiber A C).card : ℝ)) := by
  obtain ⟨K₀, hK₀pos, hK₀⟩ := Projectivization.exists_const_affinePlaneIncidences_le_charZero.{u}
  obtain ⟨K₁, hK₁pos, hK₁⟩ := Projectivization.exists_const_affinePlaneIncidences_le_charP.{u}
  refine ⟨max K₀ K₁, lt_of_lt_of_le hK₀pos (le_max_left _ _), ?_⟩
  intro F _ p _ A M m C hM hm hp
  classical
  let P : Finset (F × F × F) := (affineFiber A C).image fiberPointMap
  let Q : Finset (F × F × F) := (affineFiber A C).image fiberPlaneMap
  have hPcard : P.card = (affineFiber A C).card :=
    Finset.card_image_of_injOn (injOn_fiberPointMap_slopeProdFibers A A C)
  have hQcard : Q.card = (affineFiber A C).card :=
    Finset.card_image_of_injOn (injOn_fiberPlaneMap_slopeProdFibers A A C)
  have hPQ : P.card ≤ Q.card := by rw [hPcard, hQcard]
  have hcol : (Projectivization.affineMaxCollinear P : ℝ) ≤ (max M (min m A.card) : ℝ) := by
    exact_mod_cast
      affineMaxCollinear_fiberPointMap_le_of_nonVertical_vertical C hM hm
  have hbase :
      (Projectivization.affinePlaneIncidences P Q : ℝ) ≤
        max K₀ K₁ * ((Q.card : ℝ) * Real.sqrt (P.card : ℝ) +
          (Projectivization.affineMaxCollinear P : ℝ) * (Q.card : ℝ)) := by
    rcases eq_or_ne p 0 with rfl | hpne
    · have : CharZero F := CharP.charP_to_charZero F
      exact (hK₀ F P Q hPQ).trans
        (mul_le_mul_of_nonneg_right (le_max_left K₀ K₁) (by positivity))
    · have hP_le : P.card ≤ p ^ 2 := by
        rw [hPcard]; exact (card_affineFiber_le C hm).trans (hp hpne)
      exact (hK₁ F p hpne P Q hPQ hP_le).trans
        (mul_le_mul_of_nonneg_right (le_max_right K₀ K₁) (by positivity))
  rw [affineEnergyAt_eq_affinePlaneIncidences A C]
  calc
    (Projectivization.affinePlaneIncidences P Q : ℝ)
        ≤ max K₀ K₁ * ((Q.card : ℝ) * Real.sqrt (P.card : ℝ) +
            (Projectivization.affineMaxCollinear P : ℝ) * (Q.card : ℝ)) := hbase
    _ = max K₀ K₁ * (((affineFiber A C).card : ℝ) ^ (3 / 2 : ℝ) +
          (Projectivization.affineMaxCollinear P : ℝ) * ((affineFiber A C).card : ℝ)) := by
        rw [hPcard, hQcard, card_mul_sqrt_eq_rpow_three_halves]
    _ ≤ max K₀ K₁ * (((affineFiber A C).card : ℝ) ^ (3 / 2 : ℝ) +
          (max M (min m A.card) : ℝ) * ((affineFiber A C).card : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (le_trans hK₀pos.le (le_max_left _ _))
        exact add_le_add_right (mul_le_mul_of_nonneg_right hcol (Nat.cast_nonneg _)) _

/-- Fixed-fiber energy bound: there is an absolute constant `K > 0` such that for every field `F`
of characteristic `p`, every finite `A ⊆ F ≃ᵃ[F] F` with at most `M` points on any line and at most
`m` points on any vertical line (and `m * |A| ≤ p²` when `p ≠ 0`), and every `C : Fˣ`,
`Q_C(A) ≤ K * (|𝒞_C(A)|^(3/2) + M * |𝒞_C(A)|)`. -/
theorem exists_const_affineEnergyAt_le :
    ∃ K : ℝ, 0 < K ∧
      ∀ (F : Type u) [Field F] (p : ℕ) [CharP F p]
        (A : Finset (F ≃ᵃ[F] F)) (M m : ℕ) (C : Fˣ),
        (∀ ℓ : AffineSubspace F (F × F), Module.finrank F ℓ.direction = 1 →
          AffineSubspace.pointLineIncidences (A.map toPoint) {ℓ} ≤ M) →
        (∀ c : F, AffineSubspace.pointLineIncidences (A.map toPoint)
          {verticalLine c} ≤ m) →
        (p ≠ 0 → m * A.card ≤ p ^ 2) →
        (affineEnergyAt A C : ℝ) ≤
          K * (((affineFiber A C).card : ℝ) ^ (3 / 2 : ℝ) +
            (M : ℝ) * ((affineFiber A C).card : ℝ)) := by
  obtain ⟨K, hKpos, hK⟩ := exists_const_affineEnergyAt_le_of_nonVertical_vertical.{u}
  refine ⟨K, hKpos, fun F _ p _ A M m C hM hm hp ↦ ?_⟩
  have hnv : ∀ s b : F,
      AffineSubspace.pointLineIncidences (A.map toPoint)
        {nonVerticalLine s b} ≤ M :=
    fun s b ↦ hM _ (finrank_direction_nonVerticalLine s b)
  have hm' : ∀ c : F,
      AffineSubspace.pointLineIncidences (A.map toPoint)
        {verticalLine c} ≤ min m M :=
    fun c ↦ le_min (hm c) (hM _ (finrank_direction_verticalLine c))
  have hp' : p ≠ 0 → min m M * A.card ≤ p ^ 2 := fun hpne ↦
    (Nat.mul_le_mul_right A.card (min_le_left m M)).trans (hp hpne)
  have hbound := hK F p A M (min m M) C hnv hm' hp'
  have hmax : (max (M : ℝ) (min ((min m M : ℕ) : ℝ) (A.card : ℝ))) ≤ (M : ℝ) := by
    have h1 : ((min m M : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast min_le_right m M
    exact max_le le_rfl ((min_le_left _ _).trans h1)
  exact hbound.trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_right hmax (Nat.cast_nonneg _)) _) hKpos.le)

end FixedFiberBounds

/-! ### 4. Asymptotic Prime-Field Point–Plane Incidence Bound -/

section PrimeFieldAsymptotic

open Projectivization

private lemma card_projectivization_fin4 (p : ℕ) [Fact p.Prime] :
    Nat.card (ℙ (ZMod p) (Fin 4 → ZMod p)) = p ^ 3 + p ^ 2 + p + 1 := by
  have h := Projectivization.card_of_finrank (ZMod p) (Fin 4 → ZMod p)
    (Module.finrank_fin_fun (ZMod p) (n := 4))
  rw [Nat.card_zmod] at h
  simpa [Finset.sum_range_succ, add_assoc, add_comm, add_left_comm] using h

private lemma card_orthogonal_single_zmod (p : ℕ) [Fact p.Prime]
    (x : ℙ (ZMod p) (Fin 4 → ZMod p)) :
    {π : ℙ (ZMod p) (Fin 4 → ZMod p) | x.orthogonal π}.ncard = p ^ 2 + p + 1 := by
  induction x using Projectivization.ind with | h v hv =>
  let f : (Fin 4 → ZMod p) →ₗ[ZMod p] ZMod p :=
    { toFun := fun w ↦ v ⬝ᵥ w
      map_add' := fun w₁ w₂ ↦ dotProduct_add v w₁ w₂
      map_smul' := fun c w ↦ by simp [dotProduct_smul] }
  let K : Submodule (ZMod p) (Fin 4 → ZMod p) := LinearMap.ker f
  have hKrank : Module.finrank (ZMod p) K = 3 := by
    obtain ⟨i, hi⟩ : ∃ i : Fin 4, v i ≠ 0 := by
      by_contra h; push Not at h; exact hv (funext h)
    have hrange : LinearMap.range f = ⊤ :=
      LinearMap.range_eq_top.mpr fun c ↦
        ⟨(c * (v i)⁻¹) • Pi.single i (1 : ZMod p), by
          simp [f, dotProduct_single, hi]⟩
    have h := LinearMap.finrank_range_add_finrank_ker f
    rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h
    exact Nat.add_left_cancel (h.trans (by norm_num : 4 = 1 + 3))
  have hcardK : Nat.card (ℙ (ZMod p) K) = p ^ 2 + p + 1 := by
    have h := Projectivization.card_of_finrank (ZMod p) K hKrank
    rw [Nat.card_zmod] at h
    simpa [Finset.sum_range_succ, add_assoc, add_comm, add_left_comm] using h
  let g : ℙ (ZMod p) K → ℙ (ZMod p) (Fin 4 → ZMod p) :=
    Projectivization.map K.subtype K.injective_subtype
  have hginj : Function.Injective g := Projectivization.map_injective _ K.injective_subtype
  have hrange_g :
      Set.range g = {π : ℙ (ZMod p) (Fin 4 → ZMod p) | (mk (ZMod p) v hv).orthogonal π} := by
    ext π
    induction π using Projectivization.ind with | h w hw =>
    simp only [Set.mem_range, Set.mem_ofPred_eq, orthogonal_mk]
    constructor
    · rintro ⟨q, hq⟩
      induction q using Projectivization.ind with | h u hu =>
      dsimp only [g] at hq
      rw [Projectivization.map_mk] at hq
      obtain ⟨a, ha⟩ := (mk_eq_mk_iff' _ _ _ _ _).mp hq
      have hu0 : v ⬝ᵥ u.1 = 0 := u.2
      have hw0 : v ⬝ᵥ (a • w) = a • (v ⬝ᵥ w) := by simp [dotProduct_smul]
      have hvw : a • (v ⬝ᵥ w) = 0 := by rw [← hw0, ha]; exact hu0
      have ha0 : a ≠ 0 := fun h0 ↦ by
        rw [h0, zero_smul] at ha
        exact hu (Subtype.ext ha.symm)
      exact (smul_eq_zero.mp hvw).resolve_left ha0
    · intro hvw
      have hwK : w ∈ K := hvw
      refine ⟨mk (ZMod p) ⟨w, hwK⟩ (fun h ↦ hw (congrArg Subtype.val h)), ?_⟩
      dsimp only [g]; rw [Projectivization.map_mk]; rfl
  rw [← hrange_g, Set.ncard_range_of_injective hginj, hcardK]

private lemma card_orthogonal_pair_zmod (p : ℕ) [Fact p.Prime]
    {x y : ℙ (ZMod p) (Fin 4 → ZMod p)} (hxy : x ≠ y) :
    {π : ℙ (ZMod p) (Fin 4 → ZMod p) | x.orthogonal π ∧ y.orthogonal π}.ncard = p + 1 := by
  induction x using Projectivization.ind with | h v hv =>
  induction y using Projectivization.ind with | h w hw =>
  let f : (Fin 4 → ZMod p) →ₗ[ZMod p] (ZMod p × ZMod p) :=
    { toFun := fun u ↦ (v ⬝ᵥ u, w ⬝ᵥ u)
      map_add' := fun u₁ u₂ ↦ Prod.ext (dotProduct_add v u₁ u₂) (dotProduct_add w u₁ u₂)
      map_smul' := fun c u ↦ Prod.ext (by simp [dotProduct_smul]) (by simp [dotProduct_smul]) }
  let K : Submodule (ZMod p) (Fin 4 → ZMod p) := LinearMap.ker f
  have hli : ¬ ∃ c : ZMod p, c • w = v := by
    rintro ⟨c, hc⟩
    exact hxy ((mk_eq_mk_iff' (ZMod p) v w hv hw).mpr ⟨c, hc⟩)
  have h2 : Module.finrank (ZMod p) (ZMod p × ZMod p) = 2 := by
    rw [Module.finrank_prod, Module.finrank_self]
  have hrange : LinearMap.range f = ⊤ := by
    by_contra hne
    have hlt : Module.finrank (ZMod p) (LinearMap.range f) < 2 := by
      have hle : Module.finrank (ZMod p) (LinearMap.range f) ≤ 2 :=
        (Submodule.finrank_le (LinearMap.range f)).trans_eq h2
      have hneq : Module.finrank (ZMod p) (LinearMap.range f) ≠ 2 := fun heq ↦
        hne (Submodule.eq_top_of_finrank_eq (heq.trans h2.symm))
      omega
    have hdual :
        ∃ a b : ZMod p, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ z ∈ LinearMap.range f, a * z.1 + b * z.2 = 0 := by
      by_cases hbot : LinearMap.range f = ⊥
      · refine ⟨1, 0, Or.inl one_ne_zero, fun u hu ↦ ?_⟩
        rw [hbot, Submodule.mem_bot] at hu
        simp [hu]
      · obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
        refine ⟨z.2, -z.1, ?_, fun u hu ↦ ?_⟩
        · by_contra hab; push Not at hab
          exact hz0 (Prod.ext (neg_eq_zero.mp hab.2) hab.1)
        · have hspan : LinearMap.range f = Submodule.span (ZMod p) {z} := by
            refine (Submodule.eq_of_le_of_finrank_eq
              (Submodule.span_singleton_le_iff_mem _ _ |>.mpr hz) ?_).symm
            have h1 : Module.finrank (ZMod p) (Submodule.span (ZMod p) {z}) = 1 :=
              finrank_span_singleton hz0
            have hge : 1 ≤ Module.finrank (ZMod p) (LinearMap.range f) := by
              rw [← h1]
              exact Submodule.finrank_mono (Submodule.span_singleton_le_iff_mem _ _ |>.mpr hz)
            omega
          rw [hspan, Submodule.mem_span_singleton] at hu
          obtain ⟨c, rfl⟩ := hu
          simp [smul_eq_mul]; ring
    obtain ⟨a, b, hab, hvan⟩ := hdual
    have hcomb : a • v + b • w = 0 := by
      ext i
      have h0 := hvan (f (Pi.single i 1)) (LinearMap.mem_range_self f _)
      simp only [f, LinearMap.coe_mk, AddHom.coe_mk, dotProduct_single, mul_one] at h0
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h0
    have ha0 : a ≠ 0 := by
      rcases hab with ha | hb
      · exact ha
      · intro ha; rw [ha, zero_smul, zero_add] at hcomb
        exact hw ((smul_eq_zero.mp hcomb).resolve_left hb)
    refine hli ⟨-(a⁻¹ * b), ?_⟩
    ext i
    have hi := congr_fun hcomb i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
    have hvi := congrArg (fun t ↦ a⁻¹ * t) (eq_neg_of_add_eq_zero_left hi)
    simp only [← mul_assoc, inv_mul_cancel₀ ha0, one_mul] at hvi
    rw [hvi]; ring
  have hKrank : Module.finrank (ZMod p) K = 2 := by
    have h := LinearMap.finrank_range_add_finrank_ker f
    rw [hrange, finrank_top, h2, Module.finrank_fin_fun] at h
    exact Nat.add_left_cancel (h.trans (by norm_num : 4 = 2 + 2))
  have hcardK : Nat.card (ℙ (ZMod p) K) = p + 1 := by
    rw [Projectivization.card_of_finrank_two (ZMod p) K hKrank, Nat.card_zmod]
  let g : ℙ (ZMod p) K → ℙ (ZMod p) (Fin 4 → ZMod p) :=
    Projectivization.map K.subtype K.injective_subtype
  have hginj : Function.Injective g := Projectivization.map_injective _ K.injective_subtype
  have hrange_g :
      Set.range g =
        {π : ℙ (ZMod p) (Fin 4 → ZMod p) |
          (mk (ZMod p) v hv).orthogonal π ∧ (mk (ZMod p) w hw).orthogonal π} := by
    ext π
    induction π using Projectivization.ind with | h u hu =>
    simp only [Set.mem_range, Set.mem_ofPred_eq, orthogonal_mk]
    constructor
    · rintro ⟨q, hq⟩
      induction q using Projectivization.ind with | h t ht =>
      dsimp only [g] at hq
      rw [Projectivization.map_mk] at hq
      obtain ⟨a, ha⟩ := (mk_eq_mk_iff' _ _ _ _ _).mp hq
      have ha0 : a ≠ 0 := fun h0 ↦ by
        rw [h0, zero_smul] at ha
        exact ht (Subtype.ext ha.symm)
      have htK : v ⬝ᵥ t.1 = 0 ∧ w ⬝ᵥ t.1 = 0 := Prod.mk.inj t.2
      have h1 : a • (v ⬝ᵥ u) = 0 := by rw [← dotProduct_smul, ha]; exact htK.1
      have h2 : a • (w ⬝ᵥ u) = 0 := by rw [← dotProduct_smul, ha]; exact htK.2
      exact ⟨(smul_eq_zero.mp h1).resolve_left ha0, (smul_eq_zero.mp h2).resolve_left ha0⟩
    · rintro ⟨hvu, hwu⟩
      have huK : u ∈ K := Prod.ext hvu hwu
      refine ⟨mk (ZMod p) ⟨u, huK⟩ (fun h ↦ hu (congrArg Subtype.val h)), ?_⟩
      dsimp only [g]; rw [Projectivization.map_mk]; rfl
  rw [← hrange_g, Set.ncard_range_of_injective hginj, hcardK]

private lemma sum_incidentDegree_moments_zmod (p : ℕ) [Fact p.Prime]
    [Fintype (ℙ (ZMod p) (Fin 4 → ZMod p))] (P : Finset (ℙ (ZMod p) (Fin 4 → ZMod p))) :
    (∑ π : ℙ (ZMod p) (Fin 4 → ZMod p), incidentDegree P π) = (p ^ 2 + p + 1) * #P ∧
      (∑ π : ℙ (ZMod p) (Fin 4 → ZMod p), (incidentDegree P π) ^ 2) =
        p ^ 2 * #P + (p + 1) * #P ^ 2 := by
  classical
  let U : Finset (ℙ (ZMod p) (Fin 4 → ZMod p)) := Finset.univ
  constructor
  · rw [show ∑ π ∈ U, incidentDegree P π = ∑ x ∈ P, incidentDegree U x from
      (sum_incidentDegree_right P U).trans (sum_incidentDegree_left P U).symm]
    have hdeg_eq : ∀ x ∈ P, incidentDegree U x = p ^ 2 + p + 1 := fun x _ ↦ by
      rw [incidentDegree_def]
      have hset :
          {π : ℙ (ZMod p) (Fin 4 → ZMod p) | π ∈ U ∧ x.orthogonal π} =
            {π : ℙ (ZMod p) (Fin 4 → ZMod p) | x.orthogonal π} := by ext π; simp [U]
      rw [hset, card_orthogonal_single_zmod p x]
    rw [Finset.sum_congr rfl hdeg_eq, Finset.sum_const, smul_eq_mul, mul_comm]
  · have hsq : ∀ π ∈ U, (incidentDegree P π) ^ 2 =
        ∑ x ∈ P, ∑ y ∈ P, if x.orthogonal π ∧ y.orthogonal π then 1 else 0 := fun π _ ↦ by
      rw [sq]
      simp only [incidentDegree_eq_card_filter, Finset.card_filter]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hx : π.orthogonal x <;> by_cases hy : π.orthogonal y <;>
        simp [hx, hy, orthogonal_comm]
    rw [Finset.sum_congr rfl hsq, Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := U) (t := P)]
    have hinner :
        ∀ x ∈ P, ∀ y ∈ P,
          (∑ π ∈ U, if x.orthogonal π ∧ y.orthogonal π then (1 : ℕ) else 0) =
            if x = y then p ^ 2 + p + 1 else p + 1 := fun x _ y _ ↦ by
      rw [← Finset.card_filter]
      have hnc :
          (U.filter fun π ↦ x.orthogonal π ∧ y.orthogonal π).card =
            {π : ℙ (ZMod p) (Fin 4 → ZMod p) | x.orthogonal π ∧ y.orthogonal π}.ncard := by
        rw [← Set.ncard_coe_finset]; congr 1; ext π; simp [U]
      rw [hnc]
      split_ifs with hxy
      · subst hxy
        have hset :
            {π : ℙ (ZMod p) (Fin 4 → ZMod p) | x.orthogonal π ∧ x.orthogonal π} =
              {π : ℙ (ZMod p) (Fin 4 → ZMod p) | x.orthogonal π} := by ext π; simp
        rw [hset, card_orthogonal_single_zmod p x]
      · exact card_orthogonal_pair_zmod p hxy
    rw [Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ hinner x hx y hy]
    have hrow :
        ∀ x ∈ P, (∑ y ∈ P, if x = y then p ^ 2 + p + 1 else p + 1) =
          p ^ 2 + (p + 1) * #P := fun x hx ↦ by
      have hsplit :
          ∀ y ∈ P, (if x = y then p ^ 2 + p + 1 else p + 1) =
            (p + 1) + (if y = x then p ^ 2 else 0) := fun y _ ↦ by
        by_cases h : x = y
        · subst h; simp; ring
        · simp [h, Ne.symm h]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
        Finset.sum_ite_eq' P x (fun _ ↦ p ^ 2), ite_eq_left hx]
      ring
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul]; ring

/-- Asymptotic prime-field point–plane incidence bound: there exists an absolute constant `C > 0`
such that for every prime `p` and all finite point and plane families `P, Q ⊆ ℙ³(ZMod p)` with
`#P ≤ #Q`, `I(P, Q) - #Q * #P / p ≤ C * (#Q * √(#P) + maxCollinear P * #Q)`. -/
theorem exists_const_hyperplaneIncidences_sub_div_le_zmod :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (P Q : Finset (ℙ (ZMod p) (Fin 4 → ZMod p))),
        #P ≤ #Q →
          (Projectivization.hyperplaneIncidences P Q : ℝ) - (#Q : ℝ) * (#P : ℝ) / (p : ℝ) ≤
            C * ((#Q : ℝ) * Real.sqrt (#P : ℝ) +
              (Projectivization.maxCollinear P : ℝ) * (#Q : ℝ)) := by
  obtain ⟨C₀, hU⟩ := rudnevPointPlaneMegatheorem.{0}
  refine ⟨max C₀ 1, lt_of_lt_of_le hU.pos (le_max_left _ _), fun p _ P Q hPQ ↦ ?_⟩
  by_cases hPsmall : #P ≤ p ^ 2
  · have hRud := (hU.rudnevPointPlaneBound_zmod p).apply hPQ hPsmall
    have hdiv_nonneg : (0 : ℝ) ≤ (#Q : ℝ) * (#P : ℝ) / (p : ℝ) := by positivity
    have hR_nonneg : (0 : ℝ) ≤ (#Q : ℝ) * Real.sqrt (#P : ℝ) + (maxCollinear P : ℝ) * (#Q : ℝ) := by
      positivity
    calc
      (hyperplaneIncidences P Q : ℝ) - (#Q : ℝ) * (#P : ℝ) / (p : ℝ)
          ≤ (hyperplaneIncidences P Q : ℝ) := by linarith
      _ ≤ C₀ * ((#Q : ℝ) * Real.sqrt (#P : ℝ) + (maxCollinear P : ℝ) * (#Q : ℝ)) := hRud
      _ ≤ max C₀ 1 * ((#Q : ℝ) * Real.sqrt (#P : ℝ) + (maxCollinear P : ℝ) * (#Q : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hR_nonneg
  · classical
    have hp_prime : p.Prime := Fact.out
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
    have hPlarge : p ^ 2 < #P := not_le.mp hPsmall
    let _ : Fintype (ℙ (ZMod p) (Fin 4 → ZMod p)) := Fintype.ofFinite _
    let U : Finset (ℙ (ZMod p) (Fin 4 → ZMod p)) := Finset.univ
    have hUcard : U.card = p ^ 3 + p ^ 2 + p + 1 := by
      rw [Finset.card_univ, Fintype.card_eq_nat_card, card_projectivization_fin4 p]
    let d : ℙ (ZMod p) (Fin 4 → ZMod p) → ℕ := fun π ↦ incidentDegree P π
    obtain ⟨hsum1, hsum2⟩ := sum_incidentDegree_moments_zmod p P
    let N : ℝ := (U.card : ℝ)
    let μ : ℝ := ((p : ℝ) ^ 2 + (p : ℝ) + 1) * (#P : ℝ) / N
    have hN_eq : N = (p : ℝ) ^ 3 + (p : ℝ) ^ 2 + (p : ℝ) + 1 := by
      dsimp [N]; rw [hUcard]; push_cast; ring
    have hN_pos : 0 < N := by rw [hN_eq]; positivity
    have hsum1R : (∑ π ∈ U, (d π : ℝ)) = ((p : ℝ) ^ 2 + (p : ℝ) + 1) * (#P : ℝ) := by
      exact_mod_cast hsum1
    have hsum2R : (∑ π ∈ U, (d π : ℝ) ^ 2) =
        (p : ℝ) ^ 2 * (#P : ℝ) + ((p : ℝ) + 1) * (#P : ℝ) ^ 2 := by
      exact_mod_cast hsum2
    have hvar_eq :
        ∑ π ∈ U, ((d π : ℝ) - μ) ^ 2 = (∑ π ∈ U, (d π : ℝ) ^ 2) - N * μ ^ 2 := by
      have hexp : ∀ π ∈ U, ((d π : ℝ) - μ) ^ 2 = (d π : ℝ) ^ 2 - 2 * μ * (d π : ℝ) + μ ^ 2 :=
        fun _ _ ↦ by ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hsum1R]
      have hNμ : N * μ = ((p : ℝ) ^ 2 + (p : ℝ) + 1) * (#P : ℝ) := by
        dsimp [μ]; field_simp [hN_pos.ne']
      dsimp [N]; rw [← hNμ]; ring
    have hvar_le : ∑ π ∈ U, ((d π : ℝ) - μ) ^ 2 ≤ (p : ℝ) ^ 2 * (#P : ℝ) := by
      rw [hvar_eq, hsum2R]
      have hcoef : ((p : ℝ) + 1) * N ≤ ((p : ℝ) ^ 2 + (p : ℝ) + 1) ^ 2 := by
        rw [hN_eq]; nlinarith [sq_nonneg (p : ℝ)]
      have hterm : ((p : ℝ) + 1) * (#P : ℝ) ^ 2 ≤ N * μ ^ 2 := by
        dsimp [μ]
        rw [div_pow, mul_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hN_pos 2)]
        have h1 : ((p : ℝ) + 1) * (#P : ℝ) ^ 2 * N ^ 2 =
            (((p : ℝ) + 1) * N) * (N * (#P : ℝ) ^ 2) := by ring
        have h2 : N * (((p : ℝ) ^ 2 + (p : ℝ) + 1) ^ 2 * (#P : ℝ) ^ 2) =
            ((p : ℝ) ^ 2 + (p : ℝ) + 1) ^ 2 * (N * (#P : ℝ) ^ 2) := by ring
        rw [h1, h2]
        exact mul_le_mul_of_nonneg_right hcoef (by positivity)
      linarith
    have hvar_Q : ∑ π ∈ Q, ((d π : ℝ) - μ) ^ 2 ≤ (p : ℝ) ^ 2 * (#P : ℝ) :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Q) fun _ _ _ ↦
        sq_nonneg _).trans hvar_le
    have hdiff :
        (hyperplaneIncidences P Q : ℝ) - (#Q : ℝ) * μ = ∑ π ∈ Q, ((d π : ℝ) - μ) := by
      have hincQ : (hyperplaneIncidences P Q : ℝ) = ∑ π ∈ Q, (d π : ℝ) := by
        rw [← sum_incidentDegree_right P Q]; exact_mod_cast rfl
      rw [hincQ, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hcs :
        (hyperplaneIncidences P Q : ℝ) - (#Q : ℝ) * μ ≤
          (p : ℝ) * Real.sqrt ((#Q : ℝ) * (#P : ℝ)) := by
      have hcs_sq :
          ((hyperplaneIncidences P Q : ℝ) - (#Q : ℝ) * μ) ^ 2 ≤
            (#Q : ℝ) * ((p : ℝ) ^ 2 * (#P : ℝ)) := by
        rw [hdiff]
        have h := Finset.sum_mul_sq_le_sq_mul_sq Q (fun _ ↦ (1 : ℝ)) (fun π ↦ (d π : ℝ) - μ)
        simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
        exact h.trans (mul_le_mul_of_nonneg_left hvar_Q (Nat.cast_nonneg _))
      have hsq_le :
          ((hyperplaneIncidences P Q : ℝ) - (#Q : ℝ) * μ) ^ 2 ≤
            ((p : ℝ) * Real.sqrt ((#Q : ℝ) * (#P : ℝ))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith
      exact le_of_sq_le_sq hsq_le (by positivity)
    have hμ_le : μ ≤ (#P : ℝ) / (p : ℝ) := by
      dsimp [μ]; rw [div_le_div_iff₀ hN_pos hp_pos, hN_eq]
      nlinarith [Nat.cast_nonneg (α := ℝ) #P]
    have hp_sqrt_le :
        (p : ℝ) * Real.sqrt ((#Q : ℝ) * (#P : ℝ)) ≤ (#Q : ℝ) * Real.sqrt (#P : ℝ) := by
      have hp_le_sqrtP : (p : ℝ) ≤ Real.sqrt (#P : ℝ) := by
        rw [← Real.sqrt_sq hp_pos.le]; exact Real.sqrt_le_sqrt (by exact_mod_cast hPlarge.le)
      have hsqrtP_le_sqrtQ : Real.sqrt (#P : ℝ) ≤ Real.sqrt (#Q : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast hPQ)
      rw [Real.sqrt_mul (Nat.cast_nonneg #Q)]
      calc
        (p : ℝ) * (Real.sqrt (#Q : ℝ) * Real.sqrt (#P : ℝ))
            ≤ Real.sqrt (#P : ℝ) * (Real.sqrt (#Q : ℝ) * Real.sqrt (#P : ℝ)) :=
              mul_le_mul_of_nonneg_right hp_le_sqrtP (by positivity)
        _ ≤ Real.sqrt (#Q : ℝ) * (Real.sqrt (#Q : ℝ) * Real.sqrt (#P : ℝ)) :=
              mul_le_mul_of_nonneg_right hsqrtP_le_sqrtQ (by positivity)
        _ = (Real.sqrt (#Q : ℝ) * Real.sqrt (#Q : ℝ)) * Real.sqrt (#P : ℝ) := by ring
        _ = (#Q : ℝ) * Real.sqrt (#P : ℝ) := by rw [Real.mul_self_sqrt (Nat.cast_nonneg #Q)]
    have hQμ_le : (#Q : ℝ) * μ ≤ (#Q : ℝ) * (#P : ℝ) / (p : ℝ) := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hμ_le (Nat.cast_nonneg _)
    have hR_nonneg : (0 : ℝ) ≤ (#Q : ℝ) * Real.sqrt (#P : ℝ) + (maxCollinear P : ℝ) * (#Q : ℝ) := by
      positivity
    have hcoll_nonneg : (0 : ℝ) ≤ (maxCollinear P : ℝ) * (#Q : ℝ) := by positivity
    calc
      (hyperplaneIncidences P Q : ℝ) - (#Q : ℝ) * (#P : ℝ) / (p : ℝ)
          ≤ (hyperplaneIncidences P Q : ℝ) - (#Q : ℝ) * μ := by linarith
      _ ≤ (p : ℝ) * Real.sqrt ((#Q : ℝ) * (#P : ℝ)) := hcs
      _ ≤ (#Q : ℝ) * Real.sqrt (#P : ℝ) := hp_sqrt_le
      _ ≤ 1 * ((#Q : ℝ) * Real.sqrt (#P : ℝ) + (maxCollinear P : ℝ) * (#Q : ℝ)) := by linarith
      _ ≤ max C₀ 1 * ((#Q : ℝ) * Real.sqrt (#P : ℝ) + (maxCollinear P : ℝ) * (#Q : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hR_nonneg

end PrimeFieldAsymptotic

/-! ### 5. Non-Vacuity Witness on `ℚ ≃ᵃ[ℚ] ℚ` -/

section Witness

open Finset

private def ratWitnessElem : Fin 4 → ℚ ≃ᵃ[ℚ] ℚ
  | 0 => ofSlopeIntercept 1 0
  | 1 => ofSlopeIntercept 1 1
  | 2 => ofSlopeIntercept (Units.mk0 2 two_ne_zero) 0
  | 3 => ofSlopeIntercept (Units.mk0 2 two_ne_zero) 2

private def ratWitnessPair : Fin 8 → (ℚ ≃ᵃ[ℚ] ℚ) × (ℚ ≃ᵃ[ℚ] ℚ)
  | 0 => (ratWitnessElem 0, ratWitnessElem 2)
  | 1 => (ratWitnessElem 0, ratWitnessElem 3)
  | 2 => (ratWitnessElem 1, ratWitnessElem 2)
  | 3 => (ratWitnessElem 1, ratWitnessElem 3)
  | 4 => (ratWitnessElem 2, ratWitnessElem 0)
  | 5 => (ratWitnessElem 2, ratWitnessElem 1)
  | 6 => (ratWitnessElem 3, ratWitnessElem 0)
  | 7 => (ratWitnessElem 3, ratWitnessElem 1)

private def ratFiberPt : Fin 8 → ℚ × ℚ × ℚ
  | 0 => (1, 0, 0) | 1 => (1, 0, 2) | 2 => (1, 1, 0) | 3 => (1, 1, 2)
  | 4 => (2, 0, 0) | 5 => (2, 0, 2) | 6 => (2, 2, 0) | 7 => (2, 2, 2)

private def ratFiberPl : Fin 8 → ℚ × ℚ × ℚ
  | 0 => (0, -1, 0) | 1 => (0, -1, 2) | 2 => (1, -1, 0) | 3 => (1, -1, 2)
  | 4 => (0, -2, 0) | 5 => (0, -2, 2) | 6 => (2, -2, 0) | 7 => (2, -2, 2)

private lemma ratWitnessPair_injective : Function.Injective ratWitnessPair := by
  intro i j h
  have hp := congrArg fiberPointMap h
  fin_cases i <;> fin_cases j <;> simp [ratWitnessPair, ratWitnessElem] at hp ⊢

private lemma ratFiberPt_eq (i : Fin 8) :
    fiberPointMap (ratWitnessPair i) = ratFiberPt i := by
  fin_cases i <;> simp [ratWitnessPair, ratWitnessElem, ratFiberPt]

private lemma ratFiberPl_eq (i : Fin 8) :
    fiberPlaneMap (ratWitnessPair i) = ratFiberPl i := by
  fin_cases i <;> simp [ratWitnessPair, ratWitnessElem, ratFiberPl]

private lemma card_filter_pair_nonVerticalLine_le_one {x y₁ y₂ s b : ℚ}
    [DecidablePred fun p : ℚ × ℚ ↦ p ∈ nonVerticalLine s b] (hy : y₁ ≠ y₂) :
    (({((x, y₁) : ℚ × ℚ), (x, y₂)} : Finset (ℚ × ℚ)).filter
      fun p ↦ p ∈ nonVerticalLine s b).card ≤ 1 := by
  let S : Finset (ℚ × ℚ) := {(x, y₁), (x, y₂)}
  change (S.filter fun p ↦ p ∈ nonVerticalLine s b).card ≤ 1
  by_contra h
  have hS : S.card = 2 := Finset.card_pair fun heq ↦ hy (Prod.mk.inj heq).2
  have heq : S.filter (fun p ↦ p ∈ nonVerticalLine s b) = S :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
  have h0 : (x, y₁) ∈ nonVerticalLine s b :=
    (Finset.mem_filter.mp (by rw [heq]; simp [S])).2
  have h1 : (x, y₂) ∈ nonVerticalLine s b :=
    (Finset.mem_filter.mp (by rw [heq]; simp [S])).2
  simp only [mem_nonVerticalLine_iff] at h0 h1
  exact hy (h0.trans h1.symm)

/-- Concrete non-vacuity witness on `ℚ ≃ᵃ[ℚ] ℚ`: for the 4-element set
`A = {x, x + 1, 2x, 2x + 2}` and `C = 2`, the slope-product fiber `𝒞₂(A)` has cardinality `8`,
the fixed-fiber energy is `Q₂(A) = 20`, every planar line meets `A.map toPoint` in at most
`M = 2` points, and every vertical line meets `A.map toPoint` in at most `m = 2` points. -/
theorem quadruple_rat_fiber_energy_witness :
    let u₂ : ℚˣ := Units.mk0 2 two_ne_zero
    let A : Finset (ℚ ≃ᵃ[ℚ] ℚ) :=
      {ofSlopeIntercept 1 0, ofSlopeIntercept 1 1,
       ofSlopeIntercept u₂ 0, ofSlopeIntercept u₂ 2}
    (affineFiber A u₂).card = 8 ∧
      affineEnergyAt A u₂ = 20 ∧
      (∀ ℓ : AffineSubspace ℚ (ℚ × ℚ), Module.finrank ℚ ℓ.direction = 1 →
        AffineSubspace.pointLineIncidences (A.map toPoint) {ℓ} ≤ 2) ∧
      (∀ c : ℚ, AffineSubspace.pointLineIncidences (A.map toPoint)
        {verticalLine c} ≤ 2) := by
  classical
  intro u₂ A
  have hA_def : A = {ratWitnessElem 0, ratWitnessElem 1, ratWitnessElem 2, ratWitnessElem 3} := rfl
  have hpts : A.map toPoint = {(1, 0), (1, 1), (2, 0), (2, 2)} := by
    ext p; simp [hA_def, ratWitnessElem]
  have hnv : ∀ s b : ℚ,
      AffineSubspace.pointLineIncidences (A.map toPoint)
        {nonVerticalLine s b} ≤ 2 := by
    intro s b
    rw [AffineSubspace.pointLineIncidences_singleton_right, hpts]
    have hsplit :
        ({((1 : ℚ), (0 : ℚ)), (1, 1), (2, 0), (2, 2)} : Finset (ℚ × ℚ)) =
          {((1 : ℚ), (0 : ℚ)), (1, 1)} ∪ {((2 : ℚ), (0 : ℚ)), (2, 2)} := by
      ext p; simp; tauto
    rw [hsplit, Finset.filter_union]
    exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add (card_filter_pair_nonVerticalLine_le_one (x := 1) (by norm_num))
        (card_filter_pair_nonVerticalLine_le_one (x := 2) (by norm_num)))
  have hv : ∀ c : ℚ,
      AffineSubspace.pointLineIncidences (A.map toPoint)
        {verticalLine c} ≤ 2 := by
    intro c
    rw [AffineSubspace.pointLineIncidences_singleton_right, hpts]
    by_cases hc1 : c = 1
    · subst hc1
      refine (Finset.card_le_card (t := ({((1 : ℚ), (0 : ℚ)), (1, 1)} : Finset (ℚ × ℚ))) ?_).trans
        Finset.card_le_two
      intro ⟨x, y⟩ hp
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        mem_verticalLine_iff, Prod.mk.injEq] at hp ⊢
      rcases hp with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hx⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · norm_num at hx
      · norm_num at hx
    · refine (Finset.card_le_card (t := ({((2 : ℚ), (0 : ℚ)), (2, 2)} : Finset (ℚ × ℚ))) ?_).trans
        Finset.card_le_two
      intro ⟨x, y⟩ hp
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        mem_verticalLine_iff, Prod.mk.injEq] at hp ⊢
      rcases hp with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hx⟩
      · exact absurd hx.symm hc1
      · exact absurd hx.symm hc1
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
  have hlines : ∀ ℓ : AffineSubspace ℚ (ℚ × ℚ), Module.finrank ℚ ℓ.direction = 1 →
      AffineSubspace.pointLineIncidences (A.map toPoint) {ℓ} ≤ 2 := by
    intro ℓ hℓ
    rcases eq_verticalLine_or_nonVerticalLine_of_finrank_eq_one hℓ with
      ⟨c, rfl⟩ | ⟨s, b, rfl⟩
    · exact hv c
    · exact hnv s b
  let embF : Fin 8 ↪ (ℚ ≃ᵃ[ℚ] ℚ) × (ℚ ≃ᵃ[ℚ] ℚ) := ⟨ratWitnessPair, ratWitnessPair_injective⟩
  have hfib_eq : affineFiber A u₂ = Finset.univ.map embF := by
    ext ⟨g, v⟩
    simp only [mem_affineFiber_iff, hA_def, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_map, Finset.mem_univ, true_and, embF, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hg, hv, hsl⟩
      rcases hg with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
      · simp [ratWitnessElem, u₂, Units.ext_iff] at hsl
      · simp [ratWitnessElem, u₂, Units.ext_iff] at hsl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · simp [ratWitnessElem, u₂, Units.ext_iff] at hsl
      · simp [ratWitnessElem, u₂, Units.ext_iff] at hsl
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨5, rfl⟩
      · simp [ratWitnessElem, u₂, Units.ext_iff] at hsl
      · simp [ratWitnessElem, u₂, Units.ext_iff] at hsl
      · exact ⟨6, rfl⟩
      · exact ⟨7, rfl⟩
      · simp [ratWitnessElem, u₂, Units.ext_iff] at hsl
      · simp [ratWitnessElem, u₂, Units.ext_iff] at hsl
    · rintro ⟨i, hi⟩
      rcases Prod.mk.inj hi with ⟨rfl, rfl⟩
      fin_cases i <;> simp [ratWitnessElem, u₂]
  have hfib_card : (affineFiber A u₂).card = 8 := by
    rw [hfib_eq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have henergy : affineEnergyAt A u₂ = 20 := by
    rw [affineEnergyAt_eq_affinePlaneIncidences,
      Projectivization.affinePlaneIncidences_eq_card_filter]
    have hmem_fib (i : Fin 8) : ratWitnessPair i ∈ (slopeProdFibers A A u₂ : Set _) := by
      rw [Finset.mem_coe, ← affineFiber_def, hfib_eq]
      exact Finset.mem_map_of_mem embF (Finset.mem_univ i)
    let embP : Fin 8 ↪ ℚ × ℚ × ℚ :=
      ⟨ratFiberPt, fun i j h ↦ ratWitnessPair_injective <|
        injOn_fiberPointMap_slopeProdFibers A A u₂ (hmem_fib i) (hmem_fib j)
          (by rw [ratFiberPt_eq, ratFiberPt_eq]; exact h)⟩
    let embQ : Fin 8 ↪ ℚ × ℚ × ℚ :=
      ⟨ratFiberPl, fun i j h ↦ ratWitnessPair_injective <|
        injOn_fiberPlaneMap_slopeProdFibers A A u₂ (hmem_fib i) (hmem_fib j)
          (by rw [ratFiberPl_eq, ratFiberPl_eq]; exact h)⟩
    have hP_eq : (affineFiber A u₂).image fiberPointMap = Finset.univ.map embP := by
      rw [hfib_eq]; ext p; simp [embF, embP, ratFiberPt_eq]; rfl
    have hQ_eq : (affineFiber A u₂).image fiberPlaneMap = Finset.univ.map embQ := by
      rw [hfib_eq]; ext q; simp [embF, embQ, ratFiberPl_eq]; rfl
    have hprod :
        (affineFiber A u₂).image fiberPointMap ×ˢ
            (affineFiber A u₂).image fiberPlaneMap =
          (Finset.univ : Finset (Fin 8 × Fin 8)).map (embP.prodMap embQ) := by
      ext ⟨p, q⟩; simp [hP_eq, hQ_eq, Function.Embedding.prodMap]
    rw [hprod, Finset.filter_map, Finset.card_map, Finset.card_filter, Fintype.sum_prod_type]
    have hsimp (i j : Fin 8) :
        (if ((embP.prodMap embQ) (i, j)).1.2.2 =
              ((embP.prodMap embQ) (i, j)).2.1 * ((embP.prodMap embQ) (i, j)).1.1 +
                ((embP.prodMap embQ) (i, j)).2.2.1 * ((embP.prodMap embQ) (i, j)).1.2.1 +
                ((embP.prodMap embQ) (i, j)).2.2.2 then 1 else 0) =
          if (ratFiberPt i).2.2 =
              (ratFiberPl j).1 * (ratFiberPt i).1 +
                (ratFiberPl j).2.1 * (ratFiberPt i).2.1 + (ratFiberPl j).2.2 then 1 else 0 := rfl
    simp_rw [Function.comp_apply, hsimp, Fin.sum_univ_eight]
    dsimp only [ratFiberPt, ratFiberPl]
    norm_num
  exact ⟨hfib_card, henergy, hlines, hv⟩

end Witness

end Papers.arxiv_1911_03401

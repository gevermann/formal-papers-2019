module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Additive.Energy
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Coset–Line Geometry and Group Energies in the 1D Affine Group

Foundational coordinate, geometric, coset-theoretic, and group-energy infrastructure for the
one-dimensional affine group `F ≃ᵃ[F] F` over a field `F`, corresponding to the introductory setup
and subgroup/coset dictionary of Giorgis Petridis, Oliver Roche-Newton, Misha Rudnev, and Audie
Warren, *An Energy Bound in the Affine Group* (`main.tex`).

## Main declarations

- **1D affine group coordinates (`AffineEquiv`)**:
  - `instMulAction`, `smul_apply`: evaluation action of `P ≃ᵃ[k] P` on `P`.
  - `slope`, `intercept`: nonzero slope unit `g 1 - g 0 : Fˣ` and
    intercept `g 0 : F` of `g : F ≃ᵃ[F] F` (`slope_def`, `coe_slope`, `intercept_def`,
    `apply_eq_slope_mul_add_intercept`, `ext_slope_intercept`, `slope_inv_mul`,
    `intercept_inv_mul`).
  - `ofSlopeIntercept`, `coordEquiv`, `instDecidableEq`,
    `toPoint`: explicit constructor `x ↦ a * x + b`, coordinate bijection
    `(F ≃ᵃ[F] F) ≃ Fˣ × F`, decidable equality, and punctured-plane embedding into
    `{p : F × F | p.1 ≠ 0}` (`ofSlopeIntercept_def`, `coordEquiv_def`, `toPoint_def`,
    `toPoint_fst_ne_zero`, `range_toPoint`).
- **Planar affine lines and line realization (`AffineSubspace`, `AffineEquiv`)**:
  - `nonVerticalLine`, `verticalLine`,
    `IsVerticalLine`, `IsHorizontalLine`: explicit non-vertical and
    vertical lines in `F × F`, their directions and `finrank = 1` properties, injectivity, and
    the classification `eq_verticalLine_or_nonVerticalLine_of_finrank_eq_one`
    of `1`-dimensional affine subspaces of `F × F`.
  - `toAffineLine`: embedding `g ↦ {(x, y) | y = g x}` of `F ≃ᵃ[F] F` onto the
    non-vertical, non-horizontal `1`-dimensional affine subspaces of `F × F`
    (`finrank_direction_eq_one_and_not_isVerticalLine_and_not_isHorizontalLine_iff`,
    `range_toAffineLine`).
- **Unipotent subgroup, maximal tori, and coset–line dictionary (`AffineEquiv`)**:
  - `unipotentSubgroup`, `instNormalUnipotentSubgroup`,
    `maximalTorus`: normal abelian subgroup `{g | slope g = 1}` and point-stabilizer
    tori `MulAction.stabilizer (F ≃ᵃ[F] F) x` (`mul_comm_of_mem_unipotentSubgroup`,
    `mul_comm_of_mem_maximalTorus`, `maximalTorus_apply_eq_map_conj`,
    `maximalTorus_inf_unipotentSubgroup_eq_bot`, `maximalTorus_inf_maximalTorus_eq_bot`).
  - `IsUnipotentCoset`, `IsLeftTorusCoset`,
    `IsRightTorusCoset`: exact geometric dictionary identifying unipotent cosets with
    vertical lines (`smul_unipotentSubgroup_eq_preimage_verticalLine`,
    `isUnipotentCoset_iff_exists_verticalLine`), left torus cosets with parallel non-vertical lines
    of slope `-x` (`smul_maximalTorus_eq_preimage_nonVerticalLine`,
    `isLeftTorusCoset_iff_exists_nonVerticalLine`), and right torus cosets with non-vertical lines
    of fixed `y`-intercept (`op_smul_maximalTorus_eq_preimage_nonVerticalLine`,
    `isRightTorusCoset_iff_isLeftTorusCoset`), plus point–line duality
    (`direction_toAffineLine_eq_iff`, `mem_toAffineLine_iff_toPoint_mem_nonVerticalLine`).
- **Group energies, Cauchy–Schwarz, and Shkredov's inequality (`Finset`)**:
  - `leftInvQuadruples`, `affineQuadruples`, `leftInvEnergy`,
    `affineEnergy`, `prodEnergy`: quadruple sets and group energies over arbitrary
    `[Group G]` without `[DecidableEq G]`, with `[DecidableEq G]` bridges to `Finset.mulEnergy`.
  - `ncard_inv_mul_pos`, `ncard_mul_self_pos`,
    `pow_four_card_le_ncard_inv_mul_mul_affineEnergy`,
    `div_ncard_inv_mul_le_affineEnergy`,
    `pow_four_card_le_ncard_mul_mul_prodEnergy`,
    `div_ncard_mul_le_prodEnergy`: positivity and Cauchy–Schwarz lower bounds connecting
    energies to ratio-set and product-set sizes.
  - `prodEnergy_le_affineEnergy`: Shkredov's inequality `E*(A) ≤ E(A)` in any group `G`,
    together with the strict-inequality witness
    `card_prodEnergy_affineEnergy_quadruple_rat` (`26 < 32`) in `ℚ ≃ᵃ[ℚ] ℚ`.

## Source correspondence

- `main.tex`, Section 1 (lines 65–85), Section 2 (line 144), and
  Section 3 (lines 250–278, 441–461):
  - Punctured-plane coordinates, line identification, unipotent subgroup `U`, maximal tori `T(x)`,
    and coset–line correspondence (lines 65–66, 84, 144, 448–460).
  - Equation  (line 257): `affineQuadruples`, `leftInvQuadruples`.
  - Equation  (line 69): `affineEnergy`, `prodEnergy`,
    `leftInvEnergy`.
  - Equation  (line 73): `pow_four_card_le_ncard_inv_mul_mul_affineEnergy`,
    `div_ncard_inv_mul_le_affineEnergy`,
    `pow_four_card_le_ncard_mul_mul_prodEnergy`, `div_ncard_mul_le_prodEnergy`.
  - Shkredov's inequality and distinctness of `E*(A)` and `E(A)` (lines 71, 75, 252):
    `prodEnergy_le_affineEnergy`, `card_prodEnergy_affineEnergy_quadruple_rat`,
    `exists_prodEnergy_lt_affineEnergy_affineEquiv_rat`.

## Formalization Notes

None in the scope of this module (note that the transient inline display `(g_1^{-1}, g_2 g_1^{-1})`
on line 270 of `main.tex` omits a minus sign in the unused second coordinate, whereas the actual
inverse intercept `-g_2 / g_1` used on line 296 is proved in `intercept_inv` and
`intercept_inv_mul`).
-/

public section

namespace Papers.arxiv_1911_03401

open scoped Affine Pointwise Combinatorics.Additive

/-! ### 1. Coordinates and Punctured-Plane Realization of `F ≃ᵃ[F] F` -/

section AffineEquivCoords

open AffineEquiv

section EvaluationAction

variable {k V P : Type*} [Ring k] [AddCommGroup V] [Module k V] [AddTorsor V P]

/-- The group `P ≃ᵃ[k] P` of affine automorphisms acts on `P` by evaluation. -/
scoped instance instMulAction : MulAction (P ≃ᵃ[k] P) P where
  smul g x := g x
  one_smul _ := by rfl
  mul_smul _ _ _ := by rfl

@[scoped simp, grind =]
theorem smul_apply (g : P ≃ᵃ[k] P) (x : P) : g • x = g x := by rfl

end EvaluationAction

section Field

variable {F : Type*} [Field F]

/-- The nonzero slope `g 1 - g 0` of a one-dimensional affine automorphism `g : F ≃ᵃ[F] F`,
bundled as a unit in `Fˣ`. -/
def slope (g : F ≃ᵃ[F] F) : Fˣ :=
  Units.mk0 (g 1 - g 0) (sub_ne_zero.mpr fun h ↦ one_ne_zero (g.injective h))

/-- Explicit definition of `slope` via `Units.mk0`. -/
theorem slope_def (g : F ≃ᵃ[F] F) :
    slope g = Units.mk0 (g 1 - g 0) (sub_ne_zero.mpr fun h ↦ one_ne_zero (g.injective h)) := by rfl

/-- The underlying field element of `slope g` is `g 1 - g 0`. -/
theorem coe_slope (g : F ≃ᵃ[F] F) : (slope g : F) = g 1 - g 0 := by rfl

/-- The additive translation (`y`-intercept) `g 0` of `g : F ≃ᵃ[F] F`. -/
def intercept (g : F ≃ᵃ[F] F) : F := g 0

/-- Explicit definition of `intercept`. -/
theorem intercept_def (g : F ≃ᵃ[F] F) : intercept g = g 0 := by rfl

/-- Every `g : F ≃ᵃ[F] F` acts as `x ↦ slope g * x + intercept g`. -/
theorem apply_eq_slope_mul_add_intercept (g : F ≃ᵃ[F] F) (x : F) :
    g x = (slope g : F) * x + intercept g := by
  have hx : AffineMap.lineMap (0 : F) (1 : F) x = x := by simp [AffineMap.lineMap_apply]
  have hmap := g.apply_lineMap (0 : F) (1 : F) x
  rw [hx, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, smul_eq_mul, mul_comm] at hmap
  exact hmap

/-- Two `1`-dimensional affine automorphisms with equal slope and intercept are equal. -/
theorem ext_slope_intercept {g h : F ≃ᵃ[F] F} (hs : slope g = slope h)
    (hi : intercept g = intercept h) : g = h := by
  ext x
  rw [apply_eq_slope_mul_add_intercept, apply_eq_slope_mul_add_intercept, hs, hi]

@[simp, grind =]
theorem slope_one : slope (1 : F ≃ᵃ[F] F) = 1 := by ext; simp [coe_slope]

@[simp, grind =]
theorem intercept_one : intercept (1 : F ≃ᵃ[F] F) = 0 := by rfl

@[simp, grind =]
theorem slope_mul (g h : F ≃ᵃ[F] F) : slope (g * h) = slope g * slope h := by
  ext
  simp only [coe_slope, coe_mul, Function.comp_apply, Units.val_mul]
  rw [apply_eq_slope_mul_add_intercept g (h 1), apply_eq_slope_mul_add_intercept g (h 0),
    coe_slope]
  ring

@[simp, grind =]
theorem intercept_mul (g h : F ≃ᵃ[F] F) :
    intercept (g * h) = (slope g : F) * intercept h + intercept g := by
  rw [intercept_def, coe_mul, Function.comp_apply, ← intercept_def,
    apply_eq_slope_mul_add_intercept]

@[simp, grind =]
theorem slope_inv (g : F ≃ᵃ[F] F) : slope g⁻¹ = (slope g)⁻¹ := by
  apply mul_left_cancel (a := slope g)
  rw [← slope_mul, mul_inv_cancel, slope_one, mul_inv_cancel]

@[simp, grind =]
theorem intercept_inv (g : F ≃ᵃ[F] F) : intercept g⁻¹ = -(intercept g / (slope g : F)) := by
  have h0 : intercept (g * g⁻¹) = 0 := by rw [mul_inv_cancel, intercept_one]
  rw [intercept_mul] at h0
  have hs : (slope g : F) ≠ 0 := Units.ne_zero (slope g)
  field_simp [hs]
  linear_combination h0

/-- The slope of `g⁻¹ * h` is `(slope g)⁻¹ * slope h`. -/
theorem slope_inv_mul (g h : F ≃ᵃ[F] F) : slope (g⁻¹ * h) = (slope g)⁻¹ * slope h := by
  rw [slope_mul, slope_inv]

/-- The intercept of `g⁻¹ * h` is `(intercept h - intercept g) / slope g`. -/
theorem intercept_inv_mul (g h : F ≃ᵃ[F] F) :
    intercept (g⁻¹ * h) = (intercept h - intercept g) / (slope g : F) := by
  have hs : (slope g : F) ≠ 0 := Units.ne_zero (slope g)
  rw [intercept_mul, slope_inv, intercept_inv, Units.val_inv_eq_inv_val]
  field_simp [hs]
  ring

/-- Construct `x ↦ (a : F) * x + b` as an element of `F ≃ᵃ[F] F` from `a : Fˣ` and `b : F`. -/
def ofSlopeIntercept (a : Fˣ) (b : F) : F ≃ᵃ[F] F where
  toFun x := (a : F) * x + b
  invFun y := (↑a⁻¹ : F) * (y - b)
  left_inv x := by simp
  right_inv y := by simp
  linear :=
    { toFun := fun v ↦ (a : F) * v
      map_add' := fun u v ↦ mul_add (a : F) u v
      map_smul' := fun c v ↦ by simp [mul_left_comm]
      invFun := fun v ↦ (↑a⁻¹ : F) * v
      left_inv := fun v ↦ by simp
      right_inv := fun v ↦ by simp }
  map_vadd' p v := by simp [vadd_eq_add]; ring

/-- Pointwise formula for `ofSlopeIntercept` as a function. -/
theorem ofSlopeIntercept_def (a : Fˣ) (b : F) :
    (ofSlopeIntercept a b : F → F) = fun x ↦ (a : F) * x + b := by rfl

@[simp, grind =]
theorem ofSlopeIntercept_apply (a : Fˣ) (b x : F) :
    ofSlopeIntercept a b x = (a : F) * x + b := by rfl

@[simp, grind =]
theorem slope_ofSlopeIntercept (a : Fˣ) (b : F) : slope (ofSlopeIntercept a b) = a := by
  ext; simp [coe_slope]

@[simp, grind =]
theorem intercept_ofSlopeIntercept (a : Fˣ) (b : F) : intercept (ofSlopeIntercept a b) = b := by
  simp [intercept_def]

@[simp, grind =]
theorem ofSlopeIntercept_slope_intercept (g : F ≃ᵃ[F] F) :
    ofSlopeIntercept (slope g) (intercept g) = g :=
  ext_slope_intercept (slope_ofSlopeIntercept _ _) (intercept_ofSlopeIntercept _ _)

@[simp, grind =]
theorem ofSlopeIntercept_inj {a₁ a₂ : Fˣ} {b₁ b₂ : F} :
    ofSlopeIntercept a₁ b₁ = ofSlopeIntercept a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ :=
  ⟨fun h ↦ ⟨by simpa using congrArg slope h, by simpa using congrArg intercept h⟩,
    fun ⟨ha, hb⟩ ↦ by rw [ha, hb]⟩

@[simp, grind =]
theorem ofSlopeIntercept_one_zero : ofSlopeIntercept (1 : Fˣ) (0 : F) = 1 :=
  ext_slope_intercept (by simp) (by simp)

/-- Composition formula for `ofSlopeIntercept`. -/
theorem ofSlopeIntercept_mul (a₁ a₂ : Fˣ) (b₁ b₂ : F) :
    ofSlopeIntercept a₁ b₁ * ofSlopeIntercept a₂ b₂ =
      ofSlopeIntercept (a₁ * a₂) ((a₁ : F) * b₂ + b₁) :=
  ext_slope_intercept (by simp) (by simp)

/-- Inverse formula for `ofSlopeIntercept`. -/
theorem ofSlopeIntercept_inv (a : Fˣ) (b : F) :
    (ofSlopeIntercept a b)⁻¹ = ofSlopeIntercept a⁻¹ (-(b / (a : F))) :=
  ext_slope_intercept (by simp) (by simp)

variable (F) in
/-- Coordinate equivalence `(F ≃ᵃ[F] F) ≃ Fˣ × F` sending `g` to `(slope g, intercept g)`. -/
def coordEquiv : (F ≃ᵃ[F] F) ≃ Fˣ × F where
  toFun g := (slope g, intercept g)
  invFun p := ofSlopeIntercept p.1 p.2
  left_inv := ofSlopeIntercept_slope_intercept
  right_inv p := by simp

/-- Explicit definition of `coordEquiv`. -/
theorem coordEquiv_def (g : F ≃ᵃ[F] F) : coordEquiv F g = (slope g, intercept g) := by rfl

@[simp, grind =]
theorem coordEquiv_apply (g : F ≃ᵃ[F] F) : coordEquiv F g = (slope g, intercept g) := by rfl

@[simp, grind =]
theorem coordEquiv_symm_apply (p : Fˣ × F) :
    (coordEquiv F).symm p = ofSlopeIntercept p.1 p.2 := by rfl

/-- Equality of one-dimensional affine automorphisms over a field with decidable equality is
decidable via slope-intercept coordinates. -/
scoped instance instDecidableEq [DecidableEq F] : DecidableEq (F ≃ᵃ[F] F) :=
  (coordEquiv F).decidableEq

/-- Embedding of `F ≃ᵃ[F] F` into the affine plane `F × F` with the `y`-axis deleted, sending
`g` to `((slope g : F), intercept g)`. -/
def toPoint : (F ≃ᵃ[F] F) ↪ F × F where
  toFun g := ((slope g : F), intercept g)
  inj' _ _ hp := by injection hp with hs hi; exact ext_slope_intercept (Units.ext hs) hi

/-- Explicit definition of `toPoint`. -/
theorem toPoint_def (g : F ≃ᵃ[F] F) : toPoint g = ((slope g : F), intercept g) := by rfl

@[simp, grind =]
theorem toPoint_apply (g : F ≃ᵃ[F] F) : toPoint g = ((slope g : F), intercept g) := by rfl

/-- Every point `toPoint g` lies off the `y`-axis `x = 0`. -/
theorem toPoint_fst_ne_zero (g : F ≃ᵃ[F] F) : (toPoint g).1 ≠ 0 :=
  Units.ne_zero (slope g)

/-- The image of `toPoint` is precisely the punctured plane `{p : F × F | p.1 ≠ 0}`. -/
@[simp]
theorem range_toPoint : Set.range (toPoint (F := F)) = {p : F × F | p.1 ≠ 0} := by
  ext ⟨a, b⟩
  simp only [Set.mem_range, toPoint_apply, Prod.mk.injEq, Set.mem_ofPred_eq]
  exact ⟨fun ⟨g, ha, _⟩ ↦ ha ▸ Units.ne_zero (slope g),
    fun ha ↦ ⟨ofSlopeIntercept (Units.mk0 a ha) b, by simp⟩⟩

end Field

end AffineEquivCoords

/-! ### 2. Planar Affine Lines in `F × F` and Line Realization of `F ≃ᵃ[F] F` -/

section PlanarLines

open AffineSubspace

variable {F : Type*} [Field F]

/-- The non-vertical planar affine line `{(x, y) : F × F | y = s * x + b}` of slope `s` and
`y`-intercept `b`. -/
def nonVerticalLine (s b : F) : AffineSubspace F (F × F) where
  carrier := {p : F × F | p.2 = s * p.1 + b}
  smul_vsub_vadd_mem' c {p₁ p₂ p₃} h₁ h₂ h₃ := by
    simp only [Set.mem_ofPred_eq, vsub_eq_sub, vadd_eq_add, Prod.snd_add, Prod.smul_snd,
      Prod.snd_sub, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul] at h₁ h₂ h₃ ⊢
    rw [h₁, h₂, h₃]; ring

/-- Underlying point set of `nonVerticalLine`. -/
theorem nonVerticalLine_def (s b : F) :
    (nonVerticalLine s b : Set (F × F)) = {p : F × F | p.2 = s * p.1 + b} := by rfl

@[simp, grind =]
theorem mem_nonVerticalLine_iff (s b : F) (p : F × F) :
    p ∈ nonVerticalLine s b ↔ p.2 = s * p.1 + b := by rfl

/-- Presentation of `nonVerticalLine s b` through `(0, b)` with direction spanned
by `(1, s)`. -/
theorem nonVerticalLine_eq_mk' (s b : F) :
    nonVerticalLine s b = mk' ((0 : F), b) (Submodule.span F {((1 : F), s)}) := by
  ext ⟨x, y⟩
  simp only [mem_nonVerticalLine_iff, mem_mk', vsub_eq_sub, Prod.mk_sub_mk, sub_zero,
    Submodule.mem_span_singleton, Prod.smul_mk, smul_eq_mul, mul_one, Prod.mk.injEq]
  refine ⟨fun hy ↦ ⟨x, rfl, by rw [hy]; ring⟩, ?_⟩
  rintro ⟨t, rfl, ht⟩
  linear_combination -ht

/-- The direction submodule of `nonVerticalLine s b` is `F ∙ (1, s)`. -/
theorem direction_nonVerticalLine (s b : F) :
    (nonVerticalLine s b).direction = Submodule.span F {((1 : F), s)} := by
  rw [nonVerticalLine_eq_mk', direction_mk']

/-- Every non-vertical line in `F × F` has `1`-dimensional direction. -/
@[simp]
theorem finrank_direction_nonVerticalLine (s b : F) :
    Module.finrank F (nonVerticalLine s b).direction = 1 := by
  rw [direction_nonVerticalLine]; exact finrank_span_singleton (by simp)

/-- Slope and `y`-intercept uniquely determine `nonVerticalLine`. -/
theorem nonVerticalLine_injective : Function.Injective2 (nonVerticalLine (F := F)) := by
  intro s₁ s₂ b₁ b₂ h
  have h0 : ((0 : F), b₁) ∈ nonVerticalLine s₂ b₂ := by rw [← h]; simp
  have h1 : ((1 : F), s₁ + b₁) ∈ nonVerticalLine s₂ b₂ := by rw [← h]; simp
  simp only [mem_nonVerticalLine_iff, mul_zero, zero_add, mul_one] at h0 h1
  exact ⟨by linear_combination h1 - h0, h0⟩

@[simp, grind =]
theorem nonVerticalLine_inj {s₁ s₂ b₁ b₂ : F} :
    nonVerticalLine s₁ b₁ = nonVerticalLine s₂ b₂ ↔ s₁ = s₂ ∧ b₁ = b₂ :=
  nonVerticalLine_injective.eq_iff

/-- The vertical planar affine line `{(x, y) : F × F | x = c}` at `x`-coordinate `c`. -/
def verticalLine (c : F) : AffineSubspace F (F × F) where
  carrier := {p : F × F | p.1 = c}
  smul_vsub_vadd_mem' r {p₁ p₂ p₃} h₁ h₂ h₃ := by
    simp only [Set.mem_ofPred_eq, vsub_eq_sub, vadd_eq_add, Prod.fst_add, Prod.smul_fst,
      Prod.fst_sub, smul_eq_mul] at h₁ h₂ h₃ ⊢
    rw [h₁, h₂, h₃]; ring

/-- Underlying point set of `verticalLine`. -/
theorem verticalLine_def (c : F) :
    (verticalLine c : Set (F × F)) = {p : F × F | p.1 = c} := by rfl

@[simp, grind =]
theorem mem_verticalLine_iff (c : F) (p : F × F) :
    p ∈ verticalLine c ↔ p.1 = c := by rfl

/-- Presentation of `verticalLine c` through `(c, 0)` with direction spanned by
`(0, 1)`. -/
theorem verticalLine_eq_mk' (c : F) :
    verticalLine c = mk' (c, (0 : F)) (Submodule.span F {((0 : F), (1 : F))}) := by
  ext ⟨x, y⟩
  simp only [mem_verticalLine_iff, mem_mk', vsub_eq_sub, Prod.mk_sub_mk, sub_zero,
    Submodule.mem_span_singleton, Prod.smul_mk, smul_eq_mul, mul_zero, mul_one, Prod.mk.injEq]
  exact ⟨fun hx ↦ ⟨y, by simp [hx]⟩, fun ⟨_, hx, _⟩ ↦ sub_eq_zero.mp hx.symm⟩

/-- The direction submodule of `verticalLine c` is `F ∙ (0, 1)`. -/
theorem direction_verticalLine (c : F) :
    (verticalLine c).direction = Submodule.span F {((0 : F), (1 : F))} := by
  rw [verticalLine_eq_mk', direction_mk']

/-- Every vertical line in `F × F` has `1`-dimensional direction. -/
@[simp]
theorem finrank_direction_verticalLine (c : F) :
    Module.finrank F (verticalLine c).direction = 1 := by
  rw [direction_verticalLine]; exact finrank_span_singleton (by simp)

/-- The `x`-intercept `c` uniquely determines `verticalLine c`. -/
theorem verticalLine_injective : Function.Injective (verticalLine (F := F)) := by
  intro c₁ c₂ h
  have hc : (c₁, (0 : F)) ∈ verticalLine c₂ := by rw [← h]; simp
  simpa using hc

@[simp, grind =]
theorem verticalLine_inj {c₁ c₂ : F} : verticalLine c₁ = verticalLine c₂ ↔ c₁ = c₂ :=
  verticalLine_injective.eq_iff

/-- A non-vertical line is never equal to a vertical line. -/
@[simp]
theorem nonVerticalLine_ne_verticalLine (s b c : F) : nonVerticalLine s b ≠ verticalLine c := by
  intro h
  have hp : (c + 1, s * (c + 1) + b) ∈ nonVerticalLine s b := by simp
  rw [h, mem_verticalLine_iff] at hp
  dsimp at hp
  exact one_ne_zero (by linear_combination hp)

@[simp]
theorem verticalLine_ne_nonVerticalLine (c s b : F) : verticalLine c ≠ nonVerticalLine s b :=
  (nonVerticalLine_ne_verticalLine s b c).symm

/-- Every `1`-dimensional affine subspace of `F × F` is either a vertical line `x = c` or a
non-vertical line `y = s * x + b`. -/
theorem eq_verticalLine_or_nonVerticalLine_of_finrank_eq_one {ℓ : AffineSubspace F (F × F)}
    (hℓ : Module.finrank F ℓ.direction = 1) :
    (∃ c : F, ℓ = verticalLine c) ∨ (∃ s b : F, ℓ = nonVerticalLine s b) := by
  rcases ℓ.eq_bot_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · rw [direction_bot, finrank_bot] at hℓ
    exact absurd hℓ zero_ne_one
  obtain ⟨⟨v, hv_mem⟩, hv_ne, hv_span⟩ := finrank_eq_one_iff'.mp hℓ
  have hv0 : v ≠ 0 := fun h ↦ hv_ne (Subtype.ext h)
  have hdir : ℓ.direction = Submodule.span F {v} := by
    refine le_antisymm (fun w hw ↦ ?_) (Submodule.span_singleton_le_iff_mem _ _ |>.mpr hv_mem)
    obtain ⟨t, ht⟩ := hv_span ⟨w, hw⟩
    exact Submodule.mem_span_singleton.mpr ⟨t, congrArg Subtype.val ht⟩
  have hmk : ℓ = mk' p₀ (Submodule.span F {v}) := by rw [← hdir, mk'_eq hp₀]
  by_cases hv1 : v.1 = 0
  · have hv2 : v.2 ≠ 0 := fun h2 ↦ hv0 (Prod.ext hv1 h2)
    refine Or.inl ⟨p₀.1, ?_⟩
    ext ⟨x, y⟩
    rw [hmk, mem_mk', vsub_eq_sub, Submodule.mem_span_singleton, mem_verticalLine_iff]
    dsimp
    refine ⟨?_, fun hx ↦ ⟨(y - p₀.2) / v.2, ?_⟩⟩
    · rintro ⟨t, ht⟩
      have hx := congrArg Prod.fst ht
      simp only [Prod.smul_fst, smul_eq_mul, hv1, mul_zero, Prod.fst_sub] at hx
      exact sub_eq_zero.mp hx.symm
    · ext
      · simp [hv1, hx]
      · simp [smul_eq_mul, div_mul_cancel₀ _ hv2]
  · refine Or.inr ⟨v.2 / v.1, p₀.2 - v.2 / v.1 * p₀.1, ?_⟩
    ext ⟨x, y⟩
    rw [hmk, mem_mk', vsub_eq_sub, Submodule.mem_span_singleton, mem_nonVerticalLine_iff]
    dsimp
    refine ⟨?_, fun hy ↦ ⟨(x - p₀.1) / v.1, ?_⟩⟩
    · rintro ⟨t, ht⟩
      have hx := congrArg Prod.fst ht
      have hy := congrArg Prod.snd ht
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_sub, Prod.snd_sub] at hx hy
      have ht_eq : t = (x - p₀.1) / v.1 := by rw [← hx, mul_div_cancel_right₀ _ hv1]
      rw [ht_eq] at hy
      field_simp [hv1] at hy ⊢
      linear_combination -hy
    · ext
      · simp [smul_eq_mul, div_mul_cancel₀ _ hv1]
      · simp only [Prod.smul_snd, smul_eq_mul, Prod.snd_sub]
        rw [hy]
        field_simp [hv1]
        ring

/-- Predicate asserting that a planar affine subspace `ℓ` is a vertical line `x = c`. -/
def IsVerticalLine (ℓ : AffineSubspace F (F × F)) : Prop :=
  ∃ c : F, ℓ = verticalLine c

@[simp, grind =]
theorem isVerticalLine_iff (ℓ : AffineSubspace F (F × F)) :
    IsVerticalLine ℓ ↔ ∃ c : F, ℓ = verticalLine c := by rfl

/-- Predicate asserting that a planar affine subspace `ℓ` is a horizontal line `y = b`. -/
def IsHorizontalLine (ℓ : AffineSubspace F (F × F)) : Prop :=
  ∃ b : F, ℓ = nonVerticalLine 0 b

@[simp, grind =]
theorem isHorizontalLine_iff (ℓ : AffineSubspace F (F × F)) :
    IsHorizontalLine ℓ ↔ ∃ b : F, ℓ = nonVerticalLine 0 b := by rfl

end PlanarLines

section AffineLineAndCosets

open AffineEquiv

variable {F : Type*} [Field F]

/-- Embedding of `F ≃ᵃ[F] F` into planar affine subspaces, sending `g` to the line
`{(x, y) | y = g x}` of nonzero slope `slope g` and intercept `intercept g`. -/
def toAffineLine : (F ≃ᵃ[F] F) ↪ AffineSubspace F (F × F) where
  toFun g := nonVerticalLine (slope g : F) (intercept g)
  inj' _ _ heq := by
    obtain ⟨hs, hi⟩ := nonVerticalLine_inj.mp heq
    exact ext_slope_intercept (Units.ext hs) hi

/-- Explicit definition of `toAffineLine`. -/
theorem toAffineLine_def (g : F ≃ᵃ[F] F) :
    toAffineLine g = nonVerticalLine (slope g : F) (intercept g) := by rfl

@[simp, grind =]
theorem mem_toAffineLine_iff (g : F ≃ᵃ[F] F) (p : F × F) :
    p ∈ toAffineLine g ↔ p.2 = g p.1 := by
  rw [toAffineLine_def, mem_nonVerticalLine_iff, apply_eq_slope_mul_add_intercept]

/-- Every affine line `toAffineLine g` has `1`-dimensional direction. -/
@[simp]
theorem finrank_direction_toAffineLine (g : F ≃ᵃ[F] F) :
    Module.finrank F (toAffineLine g).direction = 1 := by
  rw [toAffineLine_def, finrank_direction_nonVerticalLine]

/-- The line `toAffineLine g` associated to `g : F ≃ᵃ[F] F` is never vertical. -/
theorem not_isVerticalLine_toAffineLine (g : F ≃ᵃ[F] F) : ¬ IsVerticalLine (toAffineLine g) := by
  rw [toAffineLine_def]; simp

/-- The line `toAffineLine g` associated to `g : F ≃ᵃ[F] F` is never horizontal. -/
theorem not_isHorizontalLine_toAffineLine (g : F ≃ᵃ[F] F) :
    ¬ IsHorizontalLine (toAffineLine g) := by
  rw [toAffineLine_def]; simp [Units.ne_zero (slope g)]

/-- A planar affine subspace `ℓ` is of the form `toAffineLine g` for some `g : F ≃ᵃ[F] F` if and
only if `ℓ` is `1`-dimensional, non-vertical, and non-horizontal. -/
theorem finrank_direction_eq_one_and_not_isVerticalLine_and_not_isHorizontalLine_iff
    {ℓ : AffineSubspace F (F × F)} :
    (Module.finrank F ℓ.direction = 1 ∧ ¬ IsVerticalLine ℓ ∧ ¬ IsHorizontalLine ℓ) ↔
      ∃ g : F ≃ᵃ[F] F, ℓ = toAffineLine g := by
  refine ⟨fun ⟨hdim, hv, hh⟩ ↦ ?_, ?_⟩
  · rcases eq_verticalLine_or_nonVerticalLine_of_finrank_eq_one hdim with
      ⟨c, rfl⟩ | ⟨s, b, rfl⟩
    · exact absurd ⟨c, rfl⟩ hv
    · have hs : s ≠ 0 := fun hs0 ↦ hh ⟨b, hs0 ▸ rfl⟩
      exact ⟨ofSlopeIntercept (Units.mk0 s hs) b, by simp [toAffineLine_def]⟩
  · rintro ⟨g, rfl⟩
    exact ⟨finrank_direction_toAffineLine g, not_isVerticalLine_toAffineLine g,
      not_isHorizontalLine_toAffineLine g⟩

/-- The range of `toAffineLine` consists of all `1`-dimensional non-vertical,
non-horizontal affine subspaces of `F × F`. -/
theorem range_toAffineLine :
    Set.range (toAffineLine (F := F)) =
      {ℓ : AffineSubspace F (F × F) |
        Module.finrank F ℓ.direction = 1 ∧ ¬ IsVerticalLine ℓ ∧ ¬ IsHorizontalLine ℓ} := by
  ext ℓ
  rw [Set.mem_range, Set.mem_ofPred_eq,
    finrank_direction_eq_one_and_not_isVerticalLine_and_not_isHorizontalLine_iff]
  exact exists_congr fun _ ↦ eq_comm

/-! ### 3. Unipotent Subgroup, Maximal Tori, and the Coset–Line Dictionary -/

section SubgroupsAndCosets

variable (F) in
/-- The unipotent subgroup `U = {g : F ≃ᵃ[F] F | slope g = 1}` of pure translations `x ↦ x + b`. -/
def unipotentSubgroup : Subgroup (F ≃ᵃ[F] F) where
  carrier := {g : F ≃ᵃ[F] F | slope g = 1}
  mul_mem' {g h} hg hh := by
    simp only [Set.mem_ofPred_eq, slope_mul] at hg hh ⊢
    rw [hg, hh, mul_one]
  one_mem' := slope_one
  inv_mem' {g} hg := by
    simp only [Set.mem_ofPred_eq, slope_inv] at hg ⊢
    rw [hg, inv_one]

/-- Underlying set of `unipotentSubgroup`. -/
theorem unipotentSubgroup_def :
    (unipotentSubgroup F : Set (F ≃ᵃ[F] F)) = {g : F ≃ᵃ[F] F | slope g = 1} := by rfl

@[simp, grind =]
theorem mem_unipotentSubgroup_iff {g : F ≃ᵃ[F] F} :
    g ∈ unipotentSubgroup F ↔ slope g = 1 := by rfl

/-- The unipotent subgroup `unipotentSubgroup F` is normal in `F ≃ᵃ[F] F`. -/
instance instNormalUnipotentSubgroup : (unipotentSubgroup F).Normal where
  conj_mem _ hn g := by
    rw [mem_unipotentSubgroup_iff] at hn ⊢
    rw [slope_mul, slope_mul, slope_inv, hn, mul_one, mul_inv_cancel]

/-- Any two elements of `unipotentSubgroup F` commute. -/
theorem mul_comm_of_mem_unipotentSubgroup {g h : F ≃ᵃ[F] F}
    (hg : g ∈ unipotentSubgroup F) (hh : h ∈ unipotentSubgroup F) : g * h = h * g := by
  rw [mem_unipotentSubgroup_iff] at hg hh
  apply ext_slope_intercept
  · rw [slope_mul, slope_mul, hg, hh]
  · rw [intercept_mul, intercept_mul, hg, hh, Units.val_one, one_mul, one_mul, add_comm]

/-- The maximal torus `T(x) = Stab(x)` stabilizing `x : F` under the affine action on `F`. -/
def maximalTorus (x : F) : Subgroup (F ≃ᵃ[F] F) :=
  MulAction.stabilizer (F ≃ᵃ[F] F) x

/-- Explicit definition of `maximalTorus` as `MulAction.stabilizer`. -/
theorem maximalTorus_def (x : F) :
    maximalTorus x = MulAction.stabilizer (F ≃ᵃ[F] F) x := by rfl

@[simp, grind =]
theorem mem_maximalTorus_iff {x : F} {g : F ≃ᵃ[F] F} :
    g ∈ maximalTorus x ↔ g x = x := by rfl

/-- Slope-intercept equation `intercept g = x * (1 - slope g)` characterizing `maximalTorus x`,
representing the line of slope `-x` through `(1, 0)`. -/
theorem mem_maximalTorus_iff_intercept {x : F} {g : F ≃ᵃ[F] F} :
    g ∈ maximalTorus x ↔ intercept g = x * (1 - (slope g : F)) := by
  rw [mem_maximalTorus_iff, apply_eq_slope_mul_add_intercept]
  exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

/-- Any two elements of the same maximal torus `maximalTorus x` commute. -/
theorem mul_comm_of_mem_maximalTorus {x : F} {g h : F ≃ᵃ[F] F}
    (hg : g ∈ maximalTorus x) (hh : h ∈ maximalTorus x) : g * h = h * g := by
  have hgh : g * h ∈ maximalTorus x := (maximalTorus x).mul_mem hg hh
  have hhg : h * g ∈ maximalTorus x := (maximalTorus x).mul_mem hh hg
  have hsl : slope (g * h) = slope (h * g) := by rw [slope_mul, slope_mul, mul_comm]
  apply ext_slope_intercept hsl
  rw [mem_maximalTorus_iff_intercept.mp hgh, mem_maximalTorus_iff_intercept.mp hhg, hsl]

/-- All maximal tori are conjugate: `T(g x) = g T(x) g⁻¹`. -/
theorem maximalTorus_apply_eq_map_conj (g : F ≃ᵃ[F] F) (x : F) :
    maximalTorus (g x) = (maximalTorus x).map (MulAut.conj g).toMonoidHom := by
  ext k
  simp only [mem_maximalTorus_iff, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  refine ⟨fun hk ↦ ⟨g⁻¹ * k * g, ?_, by group⟩, ?_⟩
  · simp [mul_assoc, hk, inv_def]
  · rintro ⟨h, hh, rfl⟩
    simp [mul_assoc, inv_def, hh]

/-- Every maximal torus intersects the unipotent subgroup trivially. -/
theorem maximalTorus_inf_unipotentSubgroup_eq_bot (x : F) :
    maximalTorus x ⊓ unipotentSubgroup F = ⊥ := by
  ext g
  simp only [Subgroup.mem_inf, mem_maximalTorus_iff_intercept, mem_unipotentSubgroup_iff,
    Subgroup.mem_bot]
  refine ⟨fun ⟨hi, hs⟩ ↦ ext_slope_intercept ?_ ?_, fun hg ↦ by simp [hg]⟩
  · rw [hs, slope_one]
  · rw [hi, hs, Units.val_one, sub_self, mul_zero, intercept_one]

/-- Distinct maximal tori intersect trivially. -/
theorem maximalTorus_inf_maximalTorus_eq_bot {x y : F} (hxy : x ≠ y) :
    maximalTorus x ⊓ maximalTorus y = ⊥ := by
  ext g
  simp only [Subgroup.mem_inf, mem_maximalTorus_iff_intercept, Subgroup.mem_bot]
  refine ⟨fun ⟨hx, hy⟩ ↦ ?_, fun hg ↦ by simp [hg]⟩
  have hsub : (x - y) * (1 - (slope g : F)) = 0 := by linear_combination -hx + hy
  have hs1 : (slope g : F) = 1 := by
    rcases mul_eq_zero.mp hsub with h | h
    · exact absurd (sub_eq_zero.mp h) hxy
    · exact (sub_eq_zero.mp h).symm
  have hunit : slope g = 1 := Units.ext hs1
  exact ext_slope_intercept (by rw [hunit, slope_one])
    (by rw [hx, hs1, sub_self, mul_zero, intercept_one])

/-- Predicate for cosets of the unipotent subgroup `unipotentSubgroup F`. -/
def IsUnipotentCoset (C : Set (F ≃ᵃ[F] F)) : Prop :=
  ∃ g : F ≃ᵃ[F] F, C = g • (unipotentSubgroup F : Set (F ≃ᵃ[F] F))

@[simp, grind =]
theorem isUnipotentCoset_iff (C : Set (F ≃ᵃ[F] F)) :
    IsUnipotentCoset C ↔ ∃ g : F ≃ᵃ[F] F, C = g • (unipotentSubgroup F : Set (F ≃ᵃ[F] F)) := by rfl

/-- Predicate for left cosets `g • T(x)` of maximal tori in `F ≃ᵃ[F] F`. -/
def IsLeftTorusCoset (C : Set (F ≃ᵃ[F] F)) : Prop :=
  ∃ (g : F ≃ᵃ[F] F) (x : F), C = g • (maximalTorus x : Set (F ≃ᵃ[F] F))

@[simp, grind =]
theorem isLeftTorusCoset_iff (C : Set (F ≃ᵃ[F] F)) :
    IsLeftTorusCoset C ↔
      ∃ (g : F ≃ᵃ[F] F) (x : F), C = g • (maximalTorus x : Set (F ≃ᵃ[F] F)) := by rfl

/-- Predicate for right cosets `T(x) * g` of maximal tori in `F ≃ᵃ[F] F`. -/
def IsRightTorusCoset (C : Set (F ≃ᵃ[F] F)) : Prop :=
  ∃ (g : F ≃ᵃ[F] F) (x : F), C = MulOpposite.op g • (maximalTorus x : Set (F ≃ᵃ[F] F))

@[simp, grind =]
theorem isRightTorusCoset_iff (C : Set (F ≃ᵃ[F] F)) :
    IsRightTorusCoset C ↔
      ∃ (g : F ≃ᵃ[F] F) (x : F),
        C = MulOpposite.op g • (maximalTorus x : Set (F ≃ᵃ[F] F)) := by rfl

/-- Left cosets of `unipotentSubgroup F` correspond to vertical lines `x = slope g` in the
punctured plane. -/
theorem smul_unipotentSubgroup_eq_preimage_verticalLine (g : F ≃ᵃ[F] F) :
    g • (unipotentSubgroup F : Set (F ≃ᵃ[F] F)) =
      toPoint ⁻¹' (verticalLine (slope g : F) : Set (F × F)) := by
  ext k
  simp only [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, SetLike.mem_coe,
    mem_unipotentSubgroup_iff, slope_mul, slope_inv, Set.mem_preimage,
    mem_verticalLine_iff, toPoint_apply]
  rw [inv_mul_eq_one, Units.ext_iff, eq_comm]

/-- Right cosets of `unipotentSubgroup F` agree with left cosets by normality. -/
theorem op_smul_unipotentSubgroup_eq_smul (g : F ≃ᵃ[F] F) :
    MulOpposite.op g • (unipotentSubgroup F : Set (F ≃ᵃ[F] F)) =
      g • (unipotentSubgroup F : Set (F ≃ᵃ[F] F)) := by
  ext k
  simp only [Set.mem_smul_set, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul,
    SetLike.mem_coe, mem_unipotentSubgroup_iff]
  exact ⟨fun ⟨u, hu, h⟩ ↦ ⟨g⁻¹ * u * g, by simp [hu], by rw [← h]; group⟩,
    fun ⟨u, hu, h⟩ ↦ ⟨g * u * g⁻¹, by simp [hu], by rw [← h]; group⟩⟩

/-- Unipotent cosets in `F ≃ᵃ[F] F` are precisely the preimages under `toPoint` of vertical lines
`x = c` with `c ∈ Fˣ`. -/
theorem isUnipotentCoset_iff_exists_verticalLine {C : Set (F ≃ᵃ[F] F)} :
    IsUnipotentCoset C ↔
      ∃ c : Fˣ, C = toPoint ⁻¹' (verticalLine (c : F) : Set (F × F)) := by
  rw [isUnipotentCoset_iff]
  exact ⟨fun ⟨g, hg⟩ ↦ ⟨slope g, hg.trans (smul_unipotentSubgroup_eq_preimage_verticalLine g)⟩,
    fun ⟨c, hc⟩ ↦ ⟨ofSlopeIntercept c 0, by
      rw [hc, smul_unipotentSubgroup_eq_preimage_verticalLine, slope_ofSlopeIntercept]⟩⟩

/-- Left cosets `g • maximalTorus x` are preimages under `toPoint` of parallel non-vertical lines
of slope `-x` and `y`-intercept `slope g * x + intercept g`. -/
theorem smul_maximalTorus_eq_preimage_nonVerticalLine (g : F ≃ᵃ[F] F) (x : F) :
    g • (maximalTorus x : Set (F ≃ᵃ[F] F)) =
      toPoint ⁻¹'
        (nonVerticalLine (-x) ((slope g : F) * x + intercept g) : Set (F × F)) := by
  ext k
  simp only [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, SetLike.mem_coe, mem_maximalTorus_iff,
    coe_mul, Function.comp_apply, Set.mem_preimage, mem_nonVerticalLine_iff,
    toPoint_apply]
  have hgk : g⁻¹ (k x) = x ↔ k x = g x := by rw [inv_def, symm_apply_eq]
  rw [hgk, apply_eq_slope_mul_add_intercept k x, apply_eq_slope_mul_add_intercept g x]
  exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

/-- Right cosets `maximalTorus y₀ * g` are preimages under `toPoint` of non-vertical lines meeting
the deleted `y`-axis at `(0, y₀)` with slope `(intercept g - y₀) / slope g`. -/
theorem op_smul_maximalTorus_eq_preimage_nonVerticalLine (g : F ≃ᵃ[F] F) (y₀ : F) :
    MulOpposite.op g • (maximalTorus y₀ : Set (F ≃ᵃ[F] F)) =
      toPoint ⁻¹'
        (nonVerticalLine ((intercept g - y₀) / (slope g : F)) y₀ : Set (F × F)) := by
  ext k
  have hs : (slope g : F) ≠ 0 := Units.ne_zero (slope g)
  have hmem : k ∈ MulOpposite.op g • (maximalTorus y₀ : Set (F ≃ᵃ[F] F)) ↔ (k * g⁻¹) y₀ = y₀ := by
    simp only [Set.mem_smul_set, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, SetLike.mem_coe,
      mem_maximalTorus_iff]
    exact ⟨fun ⟨t, ht, htg⟩ ↦ by simpa [← htg, mul_assoc] using ht,
      fun hk ↦ ⟨k * g⁻¹, hk, by simp [mul_assoc]⟩⟩
  rw [hmem, coe_mul, Function.comp_apply, apply_eq_slope_mul_add_intercept k (g⁻¹ y₀),
    apply_eq_slope_mul_add_intercept g⁻¹ y₀, slope_inv, intercept_inv, Units.val_inv_eq_inv_val,
    Set.mem_preimage, SetLike.mem_coe, mem_nonVerticalLine_iff, toPoint_apply]
  dsimp
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · field_simp [hs] at h ⊢
    linear_combination h
  · rw [h]
    field_simp [hs]
    ring

/-- Left cosets of maximal tori are precisely the preimages under `toPoint` of all non-vertical
lines in `F × F` (including horizontal lines when `x = 0`). -/
theorem isLeftTorusCoset_iff_exists_nonVerticalLine {C : Set (F ≃ᵃ[F] F)} :
    IsLeftTorusCoset C ↔
      ∃ s b : F, C = toPoint ⁻¹' (nonVerticalLine s b : Set (F × F)) := by
  rw [isLeftTorusCoset_iff]
  refine ⟨fun ⟨g, x, hC⟩ ↦ ⟨-x, (slope g : F) * x + intercept g,
      hC.trans (smul_maximalTorus_eq_preimage_nonVerticalLine g x)⟩, ?_⟩
  rintro ⟨s, b, rfl⟩
  exact ⟨ofSlopeIntercept 1 (s + b), -s, by
    rw [smul_maximalTorus_eq_preimage_nonVerticalLine]; simp⟩

/-- Right cosets of maximal tori are also precisely the preimages under `toPoint` of all
non-vertical lines in `F × F`. -/
theorem isRightTorusCoset_iff_exists_nonVerticalLine {C : Set (F ≃ᵃ[F] F)} :
    IsRightTorusCoset C ↔
      ∃ s b : F, C = toPoint ⁻¹' (nonVerticalLine s b : Set (F × F)) := by
  rw [isRightTorusCoset_iff]
  refine ⟨fun ⟨g, y₀, hC⟩ ↦ ⟨(intercept g - y₀) / (slope g : F), y₀,
      hC.trans (op_smul_maximalTorus_eq_preimage_nonVerticalLine g y₀)⟩, ?_⟩
  rintro ⟨s, b, rfl⟩
  exact ⟨ofSlopeIntercept 1 (s + b), b, by
    rw [op_smul_maximalTorus_eq_preimage_nonVerticalLine]; simp⟩

/-- A subset of `F ≃ᵃ[F] F` is a right coset of a maximal torus if and only if it is a left coset
of (possibly another) maximal torus. -/
theorem isRightTorusCoset_iff_isLeftTorusCoset {C : Set (F ≃ᵃ[F] F)} :
    IsRightTorusCoset C ↔ IsLeftTorusCoset C :=
  isRightTorusCoset_iff_exists_nonVerticalLine.trans
    isLeftTorusCoset_iff_exists_nonVerticalLine.symm

/-- Two affine lines `toAffineLine g` and `toAffineLine h` are parallel (have the same direction)
if and only if `g` and `h` have the same slope, i.e., lie in the same unipotent coset. -/
theorem direction_toAffineLine_eq_iff {g h : F ≃ᵃ[F] F} :
    (toAffineLine g).direction = (toAffineLine h).direction ↔ slope g = slope h := by
  rw [toAffineLine_def, toAffineLine_def, direction_nonVerticalLine,
    direction_nonVerticalLine]
  refine ⟨fun hdir ↦ ?_, fun hs ↦ by rw [hs]⟩
  have hmem : ((1 : F), (slope g : F)) ∈ Submodule.span F {((1 : F), (slope h : F))} := by
    rw [← hdir]; exact Submodule.subset_span rfl
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have hc1 : c = 1 := by simpa using congrArg Prod.fst hc
  have hcs : (slope h : F) = (slope g : F) := by simpa [hc1] using congrArg Prod.snd hc
  exact Units.ext hcs.symm

/-- Point–line duality between `toAffineLine` and `toPoint`: a planar point `p` lies on the line
`toAffineLine g` if and only if `toPoint g` lies on the dual line `y = -p.1 * X + p.2`. -/
theorem mem_toAffineLine_iff_toPoint_mem_nonVerticalLine (g : F ≃ᵃ[F] F) (p : F × F) :
    p ∈ toAffineLine g ↔ toPoint g ∈ nonVerticalLine (-p.1) p.2 := by
  rw [mem_toAffineLine_iff, apply_eq_slope_mul_add_intercept,
    mem_nonVerticalLine_iff, toPoint_apply]
  dsimp
  exact ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩

end SubgroupsAndCosets

end AffineLineAndCosets

/-! ### 4. Group Energies, Cauchy–Schwarz Bounds, and Shkredov's Inequality -/

section GroupEnergies

open Finset

section Group

variable {G : Type*} [Group G]

/-- The finset of quadruples `((g, h), (u, v)) ∈ (A × B) × (A × B)` satisfying
`g⁻¹ * h = u⁻¹ * v`. -/
noncomputable def leftInvQuadruples (A B : Finset G) : Finset ((G × G) × (G × G)) :=
  @Finset.filter _ (fun q : (G × G) × (G × G) ↦ q.1.1⁻¹ * q.1.2 = q.2.1⁻¹ * q.2.2)
    (Classical.decPred _) ((A ×ˢ B) ×ˢ (A ×ˢ B))

/-- Explicit definition of `leftInvQuadruples`. -/
theorem leftInvQuadruples_def (A B : Finset G) :
    leftInvQuadruples A B =
      @Finset.filter _ (fun q : (G × G) × (G × G) ↦ q.1.1⁻¹ * q.1.2 = q.2.1⁻¹ * q.2.2)
        (Classical.decPred _) ((A ×ˢ B) ×ˢ (A ×ˢ B)) := by rfl

/-- Filter characterization of `leftInvQuadruples` under `[DecidableEq G]`. -/
theorem leftInvQuadruples_eq_filter [DecidableEq G] (A B : Finset G) :
    leftInvQuadruples A B =
      ((A ×ˢ B) ×ˢ (A ×ˢ B)).filter fun q ↦ q.1.1⁻¹ * q.1.2 = q.2.1⁻¹ * q.2.2 := by
  rw [leftInvQuadruples_def]
  exact Finset.filter_congr_decidable _ _ (Classical.decPred _)

@[simp, grind =]
theorem mem_leftInvQuadruples_iff {A B : Finset G} {q : (G × G) × (G × G)} :
    q ∈ leftInvQuadruples A B ↔
      q.1.1 ∈ A ∧ q.1.2 ∈ B ∧ q.2.1 ∈ A ∧ q.2.2 ∈ B ∧ q.1.1⁻¹ * q.1.2 = q.2.1⁻¹ * q.2.2 := by
  classical
  rw [leftInvQuadruples_eq_filter]
  simp [and_assoc]

/-- The finset `Q(A)` of quadruples `((g, h), (u, v)) ∈ (A × A) × (A × A)` satisfying
`g⁻¹ * h = u⁻¹ * v`. -/
noncomputable def affineQuadruples (A : Finset G) : Finset ((G × G) × (G × G)) :=
  leftInvQuadruples A A

/-- Explicit definition of `affineQuadruples`. -/
theorem affineQuadruples_def (A : Finset G) : affineQuadruples A = leftInvQuadruples A A := by rfl

/-- Filter characterization of `affineQuadruples` under `[DecidableEq G]`. -/
theorem affineQuadruples_eq_filter [DecidableEq G] (A : Finset G) :
    affineQuadruples A =
      ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter fun q ↦ q.1.1⁻¹ * q.1.2 = q.2.1⁻¹ * q.2.2 :=
  leftInvQuadruples_eq_filter A A

@[simp, grind =]
theorem mem_affineQuadruples_iff {A : Finset G} {q : (G × G) × (G × G)} :
    q ∈ affineQuadruples A ↔
      q.1.1 ∈ A ∧ q.1.2 ∈ A ∧ q.2.1 ∈ A ∧ q.2.2 ∈ A ∧ q.1.1⁻¹ * q.1.2 = q.2.1⁻¹ * q.2.2 :=
  mem_leftInvQuadruples_iff

/-- The asymmetric left-inverse energy
`E(A, B) = |{(g, h, u, v) ∈ A × B × A × B : g⁻¹ * h = u⁻¹ * v}|`. -/
noncomputable def leftInvEnergy (A B : Finset G) : ℕ :=
  (leftInvQuadruples A B).card

/-- Explicit definition of `leftInvEnergy`. -/
theorem leftInvEnergy_def (A B : Finset G) :
    leftInvEnergy A B = (leftInvQuadruples A B).card := by rfl

/-- The left-inverse energy `E(A) = |Q(A)| = |{(g, h, u, v) ∈ A⁴ : g⁻¹ * h = u⁻¹ * v}|`. -/
noncomputable def affineEnergy (A : Finset G) : ℕ :=
  leftInvEnergy A A

/-- Explicit definition of `affineEnergy` in terms of `leftInvEnergy`. -/
theorem affineEnergy_def (A : Finset G) : affineEnergy A = leftInvEnergy A A := by rfl

/-- `affineEnergy A` is the cardinality of `affineQuadruples A`. -/
theorem affineEnergy_eq_card_affineQuadruples (A : Finset G) :
    affineEnergy A = (affineQuadruples A).card := by rfl

/-- The product energy `E*(A) = |{(g, h, u, v) ∈ A⁴ : g * h = u * v}|`. -/
noncomputable def prodEnergy (A : Finset G) : ℕ :=
  (@Finset.filter _ (fun q : (G × G) × (G × G) ↦ q.1.1 * q.1.2 = q.2.1 * q.2.2)
    (Classical.decPred _) ((A ×ˢ A) ×ˢ (A ×ˢ A))).card

/-- Explicit definition of `prodEnergy`. -/
theorem prodEnergy_def (A : Finset G) :
    prodEnergy A =
      (@Finset.filter _ (fun q : (G × G) × (G × G) ↦ q.1.1 * q.1.2 = q.2.1 * q.2.2)
        (Classical.decPred _) ((A ×ˢ A) ×ˢ (A ×ˢ A))).card := by rfl

/-- Filter-cardinality formula for `prodEnergy` under `[DecidableEq G]`. -/
theorem prodEnergy_eq_card_filter [DecidableEq G] (A : Finset G) :
    prodEnergy A =
      (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter fun q ↦ q.1.1 * q.1.2 = q.2.1 * q.2.2).card := by
  rw [prodEnergy_def, Finset.filter_congr_decidable _ _ (Classical.decPred _)]

@[simp, grind =]
theorem leftInvQuadruples_empty_left (B : Finset G) : leftInvQuadruples ∅ B = ∅ := by ext; simp

@[simp, grind =]
theorem leftInvQuadruples_empty_right (A : Finset G) : leftInvQuadruples A ∅ = ∅ := by ext; simp

@[simp, grind =]
theorem leftInvQuadruples_singleton (a b : G) :
    leftInvQuadruples ({a} : Finset G) {b} = {((a, b), (a, b))} := by
  ext ⟨⟨g, h⟩, ⟨u, v⟩⟩
  simp only [mem_leftInvQuadruples_iff, mem_singleton, Prod.mk.injEq]
  exact ⟨fun ⟨hg, hh, hu, hv, _⟩ ↦ ⟨⟨hg, hh⟩, hu, hv⟩,
    fun ⟨⟨hg, hh⟩, hu, hv⟩ ↦ ⟨hg, hh, hu, hv, by rw [hg, hh, hu, hv]⟩⟩

@[simp, grind =]
theorem affineQuadruples_empty : affineQuadruples (∅ : Finset G) = ∅ :=
  leftInvQuadruples_empty_left ∅

@[simp, grind =]
theorem affineQuadruples_singleton (a : G) :
    affineQuadruples ({a} : Finset G) = {((a, a), (a, a))} :=
  leftInvQuadruples_singleton a a

@[simp, grind =]
theorem leftInvEnergy_empty_left (B : Finset G) : leftInvEnergy ∅ B = 0 := by
  simp [leftInvEnergy_def]

@[simp, grind =]
theorem leftInvEnergy_empty_right (A : Finset G) : leftInvEnergy A ∅ = 0 := by
  simp [leftInvEnergy_def]

@[simp, grind =]
theorem leftInvEnergy_singleton (a b : G) : leftInvEnergy ({a} : Finset G) {b} = 1 := by
  simp [leftInvEnergy_def]

@[simp, grind =]
theorem affineEnergy_empty : affineEnergy (∅ : Finset G) = 0 :=
  leftInvEnergy_empty_left ∅

@[simp, grind =]
theorem affineEnergy_singleton (a : G) : affineEnergy ({a} : Finset G) = 1 :=
  leftInvEnergy_singleton a a

@[simp, grind =]
theorem prodEnergy_empty : prodEnergy (∅ : Finset G) = 0 := by
  classical simp [prodEnergy_eq_card_filter]

@[simp, grind =]
theorem prodEnergy_singleton (a : G) : prodEnergy ({a} : Finset G) = 1 := by
  classical
  rw [prodEnergy_eq_card_filter]
  have h :
      ((({a} : Finset G) ×ˢ {a}) ×ˢ ({a} ×ˢ {a})).filter
          (fun q ↦ q.1.1 * q.1.2 = q.2.1 * q.2.2) =
        {((a, a), (a, a))} := by
    ext ⟨⟨g, h⟩, ⟨u, v⟩⟩
    simp only [mem_filter, mem_product, mem_singleton, Prod.mk.injEq]
    exact ⟨fun ⟨hmem, _⟩ ↦ hmem, fun ⟨⟨hg, hh⟩, hu, hv⟩ ↦
      ⟨⟨⟨hg, hh⟩, hu, hv⟩, by rw [hg, hh, hu, hv]⟩⟩
  rw [h, card_singleton]

/-- Monotonicity of `leftInvQuadruples` in both arguments. -/
@[gcongr]
theorem leftInvQuadruples_mono {A₁ A₂ B₁ B₂ : Finset G} (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    leftInvQuadruples A₁ B₁ ⊆ leftInvQuadruples A₂ B₂ := fun _ hq ↦ by
  simp only [mem_leftInvQuadruples_iff] at hq ⊢
  exact ⟨hA hq.1, hB hq.2.1, hA hq.2.2.1, hB hq.2.2.2.1, hq.2.2.2.2⟩

/-- Monotonicity of `affineQuadruples`. -/
@[gcongr]
theorem affineQuadruples_mono {A₁ A₂ : Finset G} (hA : A₁ ⊆ A₂) :
    affineQuadruples A₁ ⊆ affineQuadruples A₂ :=
  leftInvQuadruples_mono hA hA

/-- Monotonicity of `leftInvEnergy` in both arguments. -/
@[gcongr]
theorem leftInvEnergy_mono {A₁ A₂ B₁ B₂ : Finset G} (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    leftInvEnergy A₁ B₁ ≤ leftInvEnergy A₂ B₂ :=
  card_le_card (leftInvQuadruples_mono hA hB)

/-- Monotonicity of `affineEnergy`. -/
@[gcongr]
theorem affineEnergy_mono {A₁ A₂ : Finset G} (hA : A₁ ⊆ A₂) :
    affineEnergy A₁ ≤ affineEnergy A₂ :=
  leftInvEnergy_mono hA hA

/-- Monotonicity of `prodEnergy`. -/
@[gcongr]
theorem prodEnergy_mono {A₁ A₂ : Finset G} (hA : A₁ ⊆ A₂) :
    prodEnergy A₁ ≤ prodEnergy A₂ := by
  classical
  rw [prodEnergy_eq_card_filter, prodEnergy_eq_card_filter]
  gcongr

/-- Bridge identifying `leftInvEnergy A B` with Mathlib's `Eₘ[A⁻¹, B]`. -/
@[simp]
theorem leftInvEnergy_eq_mulEnergy [DecidableEq G] (A B : Finset G) :
    leftInvEnergy A B = Eₘ[A⁻¹, B] := by
  rw [leftInvEnergy_def, leftInvQuadruples_eq_filter, mulEnergy_eq_card_filter]
  let e : ((G × G) × (G × G)) ≃ ((G × G) × (G × G)) :=
    ((Equiv.inv G).prodCongr (Equiv.refl G)).prodCongr
      ((Equiv.inv G).prodCongr (Equiv.refl G))
  refine Finset.card_equiv e fun ⟨⟨g, h⟩, ⟨u, v⟩⟩ ↦ ?_
  simp [e]

/-- Bridge identifying `affineEnergy A` with Mathlib's `Eₘ[A⁻¹, A]`. -/
@[simp]
theorem affineEnergy_eq_mulEnergy [DecidableEq G] (A : Finset G) :
    affineEnergy A = Eₘ[A⁻¹, A] :=
  leftInvEnergy_eq_mulEnergy A A

/-- Bridge identifying `prodEnergy A` with Mathlib's `Eₘ[A]`. -/
@[simp]
theorem prodEnergy_eq_mulEnergy [DecidableEq G] (A : Finset G) :
    prodEnergy A = Eₘ[A] := by
  rw [prodEnergy_eq_card_filter, mulEnergy_eq_card_filter]

/-- Diagonal lower bound `|A| |B| ≤ E(A, B)`. -/
theorem card_mul_card_le_leftInvEnergy (A B : Finset G) :
    A.card * B.card ≤ leftInvEnergy A B := by
  classical simpa using le_mulEnergy (s := A⁻¹) (t := B)

/-- Diagonal lower bound `|A|² ≤ E(A)`. -/
theorem sq_card_le_affineEnergy (A : Finset G) : A.card ^ 2 ≤ affineEnergy A := by
  rw [sq, affineEnergy_def]; exact card_mul_card_le_leftInvEnergy A A

/-- Diagonal lower bound `|A|² ≤ E*(A)`. -/
theorem sq_card_le_prodEnergy (A : Finset G) : A.card ^ 2 ≤ prodEnergy A := by
  classical simpa using le_mulEnergy_self (s := A)

private lemma leftInvEnergy_eq_card_triples [DecidableEq G] (A B : Finset G) :
    leftInvEnergy A B =
      (((A ×ˢ A) ×ˢ B).filter fun t ↦ t.1.2 * t.1.1⁻¹ * t.2 ∈ B).card := by
  rw [leftInvEnergy_def, leftInvQuadruples_eq_filter]
  refine Finset.card_bij (fun q _ ↦ ((q.1.1, q.2.1), q.1.2)) ?_ ?_ ?_
  · rintro ⟨⟨g, h⟩, ⟨u, v⟩⟩ hq
    simp only [mem_filter, mem_product] at hq ⊢
    have hv : u * g⁻¹ * h = v := by
      calc u * g⁻¹ * h = u * (g⁻¹ * h) := by group
        _ = u * (u⁻¹ * v) := by rw [hq.2]
        _ = v := by group
    exact ⟨⟨⟨hq.1.1.1, hq.1.2.1⟩, hq.1.1.2⟩, hv.symm ▸ hq.1.2.2⟩
  · rintro ⟨⟨g₁, h₁⟩, ⟨u₁, v₁⟩⟩ hq₁ ⟨⟨g₂, h₂⟩, ⟨u₂, v₂⟩⟩ hq₂ heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
    simp only [mem_filter] at hq₁ hq₂
    have hv : v₁ = v₂ := mul_left_cancel (hq₁.2.symm.trans hq₂.2)
    subst hv; rfl
  · rintro ⟨⟨g, u⟩, h⟩ ht
    simp only [mem_filter, mem_product] at ht
    refine ⟨((g, h), (u, u * g⁻¹ * h)), ?_, rfl⟩
    simp only [mem_filter, mem_product]
    exact ⟨⟨⟨ht.1.1.1, ht.1.2⟩, ⟨ht.1.1.2, ht.2⟩⟩, by group⟩

private lemma prodEnergy_eq_card_triples [DecidableEq G] (A : Finset G) :
    prodEnergy A =
      (((A ×ˢ A) ×ˢ A).filter fun t ↦ t.2⁻¹ * t.1.1 * t.1.2 ∈ A).card := by
  rw [prodEnergy_eq_card_filter]
  refine Finset.card_bij (fun q _ ↦ ((q.1.1, q.1.2), q.2.1)) ?_ ?_ ?_
  · rintro ⟨⟨g, h⟩, ⟨u, v⟩⟩ hq
    simp only [mem_filter, mem_product] at hq ⊢
    have hv : u⁻¹ * g * h = v := by
      calc u⁻¹ * g * h = u⁻¹ * (g * h) := by group
        _ = u⁻¹ * (u * v) := by rw [hq.2]
        _ = v := by group
    exact ⟨⟨hq.1.1, hq.1.2.1⟩, hv.symm ▸ hq.1.2.2⟩
  · rintro ⟨⟨g₁, h₁⟩, ⟨u₁, v₁⟩⟩ hq₁ ⟨⟨g₂, h₂⟩, ⟨u₂, v₂⟩⟩ hq₂ heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
    simp only [mem_filter] at hq₁ hq₂
    have hv : v₁ = v₂ := mul_left_cancel (hq₁.2.symm.trans hq₂.2)
    subst hv; rfl
  · rintro ⟨⟨g, h⟩, u⟩ ht
    simp only [mem_filter, mem_product] at ht
    refine ⟨((g, h), (u, u⁻¹ * g * h)), ?_, rfl⟩
    simp only [mem_filter, mem_product]
    exact ⟨⟨ht.1.1, ⟨ht.1.2, ht.2⟩⟩, by group⟩

/-- Trivial upper bound `E(A, B) ≤ |A|² |B|`, since `(g, h, u)` uniquely determines `v`. -/
theorem leftInvEnergy_le_sq_card_mul_card (A B : Finset G) :
    leftInvEnergy A B ≤ A.card ^ 2 * B.card := by
  classical
  rw [leftInvEnergy_eq_card_triples]
  exact (card_filter_le _ _).trans_eq (by simp [sq])

/-- Trivial upper bound `E(A) ≤ |A|³` on the affine energy of a finite subset of a group. -/
theorem affineEnergy_le_pow_three_card (A : Finset G) : affineEnergy A ≤ A.card ^ 3 :=
  (leftInvEnergy_le_sq_card_mul_card A A).trans_eq (by ring)

/-- Trivial upper bound `E*(A) ≤ |A|³` on the product energy of a finite subset of a group. -/
theorem prodEnergy_le_pow_three_card (A : Finset G) : prodEnergy A ≤ A.card ^ 3 := by
  classical
  rw [prodEnergy_eq_card_triples]
  exact (card_filter_le _ _).trans_eq (by simp only [card_product]; ring)

/-! #### Cauchy–Schwarz Bounds -/

/-- Cauchy–Schwarz bound `|A|⁴ ≤ |A⁻¹ A| E(A)` under `[DecidableEq G]`. -/
theorem pow_four_card_le_card_inv_mul_mul_affineEnergy [DecidableEq G] (A : Finset G) :
    A.card ^ 4 ≤ (A⁻¹ * A).card * affineEnergy A := by
  have h := le_card_mul_mul_mulEnergy A⁻¹ A
  rw [card_inv, ← pow_add] at h
  simpa using h

/-- Cauchy–Schwarz bound `|A|⁴ ≤ |A⁻¹ A| E(A)` over an arbitrary group via `Set.ncard`. -/
theorem pow_four_card_le_ncard_inv_mul_mul_affineEnergy (A : Finset G) :
    A.card ^ 4 ≤ ((A : Set G)⁻¹ * (A : Set G)).ncard * affineEnergy A := by
  classical
  rw [← coe_inv, ← coe_mul, Set.ncard_coe_finset]
  exact pow_four_card_le_card_inv_mul_mul_affineEnergy A

private lemma card_inv_mul_pos [DecidableEq G] {A : Finset G} (hA : A.Nonempty) :
    0 < (A⁻¹ * A).card :=
  (hA.inv.mul hA).card_pos

/-- The ratio set `(A : Set G)⁻¹ * (A : Set G)` of a nonempty finset `A` has positive `ncard`. -/
theorem ncard_inv_mul_pos {A : Finset G} (hA : A.Nonempty) :
    0 < ((A : Set G)⁻¹ * (A : Set G)).ncard := by
  classical
  rw [← coe_inv, ← coe_mul, Set.ncard_coe_finset]
  exact card_inv_mul_pos hA

/-- Real-division Cauchy–Schwarz bound `|A|⁴ / |A⁻¹ A| ≤ E(A)` over any group. -/
theorem div_ncard_inv_mul_le_affineEnergy (A : Finset G) :
    (A.card : ℝ) ^ 4 / (((A : Set G)⁻¹ * (A : Set G)).ncard : ℝ) ≤ (affineEnergy A : ℝ) := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  · rw [div_le_iff₀ (Nat.cast_pos.mpr (ncard_inv_mul_pos hA)), mul_comm]
    exact_mod_cast pow_four_card_le_ncard_inv_mul_mul_affineEnergy A

/-- Real-division Cauchy–Schwarz bound `|A|⁴ / |A⁻¹ A| ≤ E(A)` under `[DecidableEq G]`. -/
theorem div_card_inv_mul_le_affineEnergy [DecidableEq G] (A : Finset G) :
    (A.card : ℝ) ^ 4 / ((A⁻¹ * A).card : ℝ) ≤ (affineEnergy A : ℝ) := by
  have hncard : ((A : Set G)⁻¹ * (A : Set G)).ncard = (A⁻¹ * A).card := by
    rw [← coe_inv, ← coe_mul, Set.ncard_coe_finset]
  simpa [hncard] using div_ncard_inv_mul_le_affineEnergy A

/-- Cauchy–Schwarz bound `|A|⁴ ≤ |A A| E*(A)` under `[DecidableEq G]`. -/
theorem pow_four_card_le_card_mul_mul_prodEnergy [DecidableEq G] (A : Finset G) :
    A.card ^ 4 ≤ (A * A).card * prodEnergy A := by
  have h := le_card_mul_mul_mulEnergy A A
  rw [← pow_add] at h
  simpa using h

/-- Cauchy–Schwarz bound `|A|⁴ ≤ |A A| E*(A)` over an arbitrary group via `Set.ncard`. -/
theorem pow_four_card_le_ncard_mul_mul_prodEnergy (A : Finset G) :
    A.card ^ 4 ≤ ((A : Set G) * (A : Set G)).ncard * prodEnergy A := by
  classical
  rw [← coe_mul, Set.ncard_coe_finset]
  exact pow_four_card_le_card_mul_mul_prodEnergy A

private lemma card_mul_self_pos [DecidableEq G] {A : Finset G} (hA : A.Nonempty) :
    0 < (A * A).card :=
  (hA.mul hA).card_pos

/-- The product set `(A : Set G) * (A : Set G)` of a nonempty finset `A` has positive `ncard`. -/
theorem ncard_mul_self_pos {A : Finset G} (hA : A.Nonempty) :
    0 < ((A : Set G) * (A : Set G)).ncard := by
  classical
  rw [← coe_mul, Set.ncard_coe_finset]
  exact card_mul_self_pos hA

/-- Real-division Cauchy–Schwarz bound `|A|⁴ / |A A| ≤ E*(A)` over any group. -/
theorem div_ncard_mul_le_prodEnergy (A : Finset G) :
    (A.card : ℝ) ^ 4 / (((A : Set G) * (A : Set G)).ncard : ℝ) ≤ (prodEnergy A : ℝ) := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  · rw [div_le_iff₀ (Nat.cast_pos.mpr (ncard_mul_self_pos hA)), mul_comm]
    exact_mod_cast pow_four_card_le_ncard_mul_mul_prodEnergy A

/-- Real-division Cauchy–Schwarz bound `|A|⁴ / |A A| ≤ E*(A)` under `[DecidableEq G]`. -/
theorem div_card_mul_le_prodEnergy [DecidableEq G] (A : Finset G) :
    (A.card : ℝ) ^ 4 / ((A * A).card : ℝ) ≤ (prodEnergy A : ℝ) := by
  have hncard : ((A : Set G) * (A : Set G)).ncard = (A * A).card := by
    rw [← coe_mul, Set.ncard_coe_finset]
  simpa [hncard] using div_ncard_mul_le_prodEnergy A

/-! #### Shkredov's Inequality (`E*(A) ≤ E(A)`) -/

omit [Group G] in
private lemma fiber_sum_mul_eq_card [DecidableEq G] (A S : Finset G) (f₁ f₂ : G × G → G)
    (hf₁ : ∀ p ∈ A ×ˢ A, f₁ p ∈ S) :
    ∑ x ∈ S, #{p ∈ A ×ˢ A | f₁ p = x} * #{p ∈ A ×ˢ A | f₂ p = x} =
      #{q ∈ (A ×ˢ A) ×ˢ (A ×ˢ A) | f₁ q.1 = f₂ q.2} := by
  simp_rw [← card_product]
  rw [← card_disjiUnion]
  · refine congrArg card ?_
    rw [Finset.ext_iff]
    rintro ⟨p₁, p₂⟩
    rw [mem_disjiUnion]
    simp only [mem_product, mem_filter]
    exact ⟨fun ⟨x, _, ⟨hp₁, hx₁⟩, ⟨hp₂, hx₂⟩⟩ ↦ ⟨⟨hp₁, hp₂⟩, hx₁.trans hx₂.symm⟩,
      fun ⟨⟨hp₁, hp₂⟩, h12⟩ ↦
        ⟨f₁ p₁, hf₁ p₁ (mem_product.mpr hp₁), ⟨hp₁, rfl⟩, ⟨hp₂, h12.symm⟩⟩⟩
  · intro x _ y _ hxy
    simp only [disjoint_left, mem_product, mem_filter]
    rintro ⟨p₁, _⟩ ⟨⟨_, rfl⟩, _⟩ ⟨⟨_, hy⟩, _⟩
    exact hxy hy

/-- Shkredov's inequality `E*(A) ≤ E(A)` in an arbitrary group `G`: rewriting `g * h = u * v` as
`u⁻¹ * g = v * h⁻¹` and applying Cauchy–Schwarz across fibers bounds `prodEnergy A` by the
geometric mean of left-inverse and right-inverse energies, both equal to `affineEnergy A`. -/
theorem prodEnergy_le_affineEnergy (A : Finset G) : prodEnergy A ≤ affineEnergy A := by
  classical
  let S : Finset G := A⁻¹ * A ∪ A * A⁻¹
  let f₁ : G × G → G := fun p ↦ p.1⁻¹ * p.2
  let f₂ : G × G → G := fun p ↦ p.1 * p.2⁻¹
  have hf₁ : ∀ p ∈ A ×ˢ A, f₁ p ∈ S := fun ⟨u, g⟩ hp ↦ by
    rw [mem_product] at hp
    exact mem_union_left _ (mul_mem_mul (mem_inv'.mpr (by simpa using hp.1)) hp.2)
  have hf₂ : ∀ p ∈ A ×ˢ A, f₂ p ∈ S := fun ⟨v, h⟩ hp ↦ by
    rw [mem_product] at hp
    exact mem_union_right _ (mul_mem_mul hp.1 (mem_inv'.mpr (by simpa using hp.2)))
  have hprod :
      prodEnergy A = ∑ x ∈ S, #{p ∈ A ×ˢ A | f₁ p = x} * #{p ∈ A ×ˢ A | f₂ p = x} := by
    rw [fiber_sum_mul_eq_card A S f₁ f₂ hf₁, prodEnergy_eq_card_filter]
    let e : ((G × G) × (G × G)) ≃ ((G × G) × (G × G)) :=
      { toFun := fun ⟨⟨g, h⟩, ⟨u, v⟩⟩ ↦ ((u, g), (v, h))
        invFun := fun ⟨⟨u, g⟩, ⟨v, h⟩⟩ ↦ ((g, h), (u, v))
        left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
    refine Finset.card_equiv e fun ⟨⟨g, h⟩, ⟨u, v⟩⟩ ↦ ?_
    simp only [mem_filter, mem_product, e, Equiv.coe_fn_mk, f₁, f₂]
    have hmul_iff : g * h = u * v ↔ u⁻¹ * g = v * h⁻¹ :=
      ⟨fun hgh ↦ by calc u⁻¹ * g = u⁻¹ * (g * h) * h⁻¹ := by group
        _ = u⁻¹ * (u * v) * h⁻¹ := by rw [hgh]
        _ = v * h⁻¹ := by group,
       fun huv ↦ by calc g * h = u * (u⁻¹ * g) * h := by group
        _ = u * (v * h⁻¹) * h := by rw [huv]
        _ = u * v := by group⟩
    tauto
  have hsq₁ : (∑ x ∈ S, #{p ∈ A ×ˢ A | f₁ p = x} ^ 2) = affineEnergy A := by
    simp_rw [sq]
    rw [fiber_sum_mul_eq_card A S f₁ f₁ hf₁, affineEnergy_def, leftInvEnergy_def,
      leftInvQuadruples_eq_filter]
  have hsq₂ : (∑ x ∈ S, #{p ∈ A ×ˢ A | f₂ p = x} ^ 2) = affineEnergy A := by
    simp_rw [sq]
    rw [fiber_sum_mul_eq_card A S f₂ f₂ hf₂, affineEnergy_def, leftInvEnergy_def,
      leftInvQuadruples_eq_filter]
    let e : ((G × G) × (G × G)) ≃ ((G × G) × (G × G)) :=
      { toFun := fun ⟨⟨v, h⟩, ⟨v', h'⟩⟩ ↦ ((v', v), (h', h))
        invFun := fun ⟨⟨v', v⟩, ⟨h', h⟩⟩ ↦ ((v, h), (v', h'))
        left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
    refine Finset.card_equiv e fun ⟨⟨v, h⟩, ⟨v', h'⟩⟩ ↦ ?_
    simp only [mem_filter, mem_product, e, Equiv.coe_fn_mk, f₂]
    have hinv_iff : v * h⁻¹ = v' * h'⁻¹ ↔ v'⁻¹ * v = h'⁻¹ * h :=
      ⟨fun hh ↦ by calc v'⁻¹ * v = v'⁻¹ * (v * h⁻¹) * h := by group
        _ = v'⁻¹ * (v' * h'⁻¹) * h := by rw [hh]
        _ = h'⁻¹ * h := by group,
       fun hh ↦ by calc v * h⁻¹ = v' * (v'⁻¹ * v) * h⁻¹ := by group
        _ = v' * (h'⁻¹ * h) * h⁻¹ := by rw [hh]
        _ = v' * h'⁻¹ := by group⟩
    tauto
  have hcs : (prodEnergy A) ^ 2 ≤ (affineEnergy A) ^ 2 := by
    calc
      (prodEnergy A) ^ 2 =
          (∑ x ∈ S, #{p ∈ A ×ˢ A | f₁ p = x} * #{p ∈ A ×ˢ A | f₂ p = x}) ^ 2 := by rw [hprod]
      _ ≤ (∑ x ∈ S, #{p ∈ A ×ˢ A | f₁ p = x} ^ 2) *
            (∑ x ∈ S, #{p ∈ A ×ˢ A | f₂ p = x} ^ 2) := Finset.sum_mul_sq_le_sq_mul_sq S _ _
      _ = (affineEnergy A) ^ 2 := by rw [hsq₁, hsq₂, sq]
  exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hcs

end Group

/-! #### Strict-Inequality Non-Vacuity Witness in `ℚ ≃ᵃ[ℚ] ℚ` -/

private def ratQuadElem : Fin 4 → ℚ ≃ᵃ[ℚ] ℚ
  | 0 => ofSlopeIntercept 1 0
  | 1 => ofSlopeIntercept 1 1
  | 2 => ofSlopeIntercept (Units.mk0 2 two_ne_zero) 0
  | 3 => ofSlopeIntercept (Units.mk0 2 two_ne_zero) 2

private lemma ratQuadElem_injective : Function.Injective ratQuadElem := by
  intro i j h
  have hp := congrArg toPoint h
  fin_cases i <;> fin_cases j <;> simp [ratQuadElem] at hp ⊢

private def ratQuadSlope : Fin 4 → ℚ
  | 0 | 1 => 1
  | 2 | 3 => 2

private def ratQuadInt : Fin 4 → ℚ
  | 0 | 2 => 0
  | 1 => 1
  | 3 => 2

private lemma coe_slope_ratQuadElem (i : Fin 4) :
    (slope (ratQuadElem i) : ℚ) = ratQuadSlope i := by
  fin_cases i <;> simp [ratQuadElem, ratQuadSlope]

private lemma intercept_ratQuadElem (i : Fin 4) :
    intercept (ratQuadElem i) = ratQuadInt i := by
  fin_cases i <;> simp [ratQuadElem, ratQuadInt]

/-- Explicit 4-element subset `{x, x + 1, 2x, 2x + 2}` of `ℚ ≃ᵃ[ℚ] ℚ` witnessing strict separation
`prodEnergy A = 26 < 32 = affineEnergy A` in Shkredov's inequality. -/
theorem card_prodEnergy_affineEnergy_quadruple_rat :
    let u₂ : ℚˣ := Units.mk0 2 two_ne_zero
    let A : Finset (ℚ ≃ᵃ[ℚ] ℚ) :=
      {ofSlopeIntercept 1 0, ofSlopeIntercept 1 1,
       ofSlopeIntercept u₂ 0, ofSlopeIntercept u₂ 2}
    A.card = 4 ∧ prodEnergy A = 26 ∧ affineEnergy A = 32 ∧ prodEnergy A < affineEnergy A := by
  intro u₂ A
  let emb : Fin 4 ↪ ℚ ≃ᵃ[ℚ] ℚ := ⟨ratQuadElem, ratQuadElem_injective⟩
  have huniv : (univ : Finset (Fin 4)) = {0, 1, 2, 3} := by
    ext i; fin_cases i <;> simp
  have hA : A = univ.map emb := by
    rw [huniv]
    ext g
    simp [A, u₂, emb, ratQuadElem]
  have hcard : A.card = 4 := by rw [hA, card_map]; simp
  let emb3 : (Fin 4 × Fin 4) × Fin 4 ↪ ((ℚ ≃ᵃ[ℚ] ℚ) × (ℚ ≃ᵃ[ℚ] ℚ)) × (ℚ ≃ᵃ[ℚ] ℚ) :=
    (emb.prodMap emb).prodMap emb
  have hmap3 : ((A ×ˢ A) ×ˢ A) = univ.map emb3 := by
    ext ⟨⟨g₁, g₂⟩, g₃⟩
    simp [hA, emb3, Function.Embedding.prodMap]
  have hmem_pt (x : ℚ ≃ᵃ[ℚ] ℚ) :
      x ∈ A ↔
        ((slope x : ℚ), intercept x) = (1, 0) ∨
          ((slope x : ℚ), intercept x) = (1, 1) ∨
          ((slope x : ℚ), intercept x) = (2, 0) ∨
          ((slope x : ℚ), intercept x) = (2, 2) := by
    rw [← toPoint.injective.mem_finset_image]
    have himg : A.image toPoint = {(1, 0), (1, 1), (2, 0), (2, 2)} := by
      ext p; simp [A, u₂]
    rw [himg]; simp
  let isElemPt (s b : ℚ) : Prop :=
    (s = 1 ∧ b = 0) ∨ (s = 1 ∧ b = 1) ∨ (s = 2 ∧ b = 0) ∨ (s = 2 ∧ b = 2)
  have hisElemPt (s b : ℚ) :
      ((s, b) = (1, 0) ∨ (s, b) = (1, 1) ∨ (s, b) = (2, 0) ∨ (s, b) = (2, 2)) ↔
        isElemPt s b := by
    simp [isElemPt]
  have hprod_pred (t : (Fin 4 × Fin 4) × Fin 4) :
      (emb3 t).2⁻¹ * (emb3 t).1.1 * (emb3 t).1.2 ∈ A ↔
        isElemPt ((ratQuadSlope t.2)⁻¹ * ratQuadSlope t.1.1 * ratQuadSlope t.1.2)
          ((ratQuadSlope t.2)⁻¹ * ratQuadSlope t.1.1 * ratQuadInt t.1.2 +
            ((ratQuadSlope t.2)⁻¹ * ratQuadInt t.1.1 + -(ratQuadInt t.2 / ratQuadSlope t.2))) := by
    rcases t with ⟨⟨i, j⟩, k⟩
    dsimp [emb3, Function.Embedding.prodMap, emb]
    rw [hmem_pt]
    simp only [slope_mul, slope_inv, intercept_mul,
      intercept_inv, Units.val_mul, Units.val_inv_eq_inv_val,
      coe_slope_ratQuadElem, intercept_ratQuadElem]
    exact hisElemPt _ _
  have haff_pred (t : (Fin 4 × Fin 4) × Fin 4) :
      (emb3 t).1.2 * (emb3 t).1.1⁻¹ * (emb3 t).2 ∈ A ↔
        isElemPt (ratQuadSlope t.1.2 * (ratQuadSlope t.1.1)⁻¹ * ratQuadSlope t.2)
          (ratQuadSlope t.1.2 * (ratQuadSlope t.1.1)⁻¹ * ratQuadInt t.2 +
            (ratQuadSlope t.1.2 * -(ratQuadInt t.1.1 / ratQuadSlope t.1.1) +
              ratQuadInt t.1.2)) := by
    rcases t with ⟨⟨i, j⟩, k⟩
    dsimp [emb3, Function.Embedding.prodMap, emb]
    rw [hmem_pt]
    simp only [slope_mul, slope_inv, intercept_mul,
      intercept_inv, Units.val_mul, Units.val_inv_eq_inv_val,
      coe_slope_ratQuadElem, intercept_ratQuadElem]
    exact hisElemPt _ _
  have hprod : prodEnergy A = 26 := by
    rw [prodEnergy_eq_card_triples, hmap3, filter_map, card_map]
    simp_rw [Function.comp_apply, hprod_pred]
    rw [card_filter, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Fin.sum_univ_four]
    dsimp only [isElemPt, ratQuadSlope, ratQuadInt]
    norm_num
  have haff : affineEnergy A = 32 := by
    rw [affineEnergy_def, leftInvEnergy_eq_card_triples, hmap3, filter_map, card_map]
    simp_rw [Function.comp_apply, haff_pred]
    rw [card_filter, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Fin.sum_univ_four]
    dsimp only [isElemPt, ratQuadSlope, ratQuadInt]
    norm_num
  exact ⟨hcard, hprod, haff, by omega⟩

/-- Non-vacuity witness showing that `prodEnergy` can be strictly smaller than
`affineEnergy` in `ℚ ≃ᵃ[ℚ] ℚ`. -/
theorem exists_prodEnergy_lt_affineEnergy_affineEquiv_rat :
    ∃ A : Finset (ℚ ≃ᵃ[ℚ] ℚ),
      A.card = 4 ∧ prodEnergy A = 26 ∧ affineEnergy A = 32 ∧ prodEnergy A < affineEnergy A :=
  ⟨_, card_prodEnergy_affineEnergy_quadruple_rat⟩

end GroupEnergies

end Papers.arxiv_1911_03401

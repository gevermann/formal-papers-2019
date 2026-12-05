module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yufeng Pei, Yunhe Sheng, Rong Tang, Kaiming
   Zhao, "Actions of monoidal categories and representations of Cartan type Lie algebras",
   arXiv:1908.02549 (v3), https://arxiv.org/abs/1908.02549, DOI:
   https://doi.org/10.1017/S147474802200007X. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Papers.arxiv_1908_02549.ShenLarssonBifunctor

/-!
# Generalized Witt Lie–Rinehart Algebras and Shen–Larsson Functors

This module formalizes the generalized Witt algebra and divergence cocycle parts of Section 4.4 of
Y. Pei, Y. Sheng, R. Tang, and K. Zhao, *Actions of monoidal categories and representations of
Cartan type Lie algebras* (`arXiv:1908.02549v3`), over arbitrary commutative rings `R` and `A`
(`[Algebra R A]`) and any finite index type `ι` (`[Fintype ι] [DecidableEq ι]`):

1. **Generalized Witt Lie–Rinehart algebras** (`GeneralizedWitt`): for pairwise commuting
   `R`-derivations `D : ι → Derivation R A A` (`hcomm : ∀ i j, ⁅D i, D j⁆ = 0`), the free
   `A`-module `ι → A` carries a Lie–Rinehart algebra structure with anchor
   `⁅w, a⁆ = ∑ i, w.coeff i * D i a` and bracket
   `⁅a • basisVec i, b • basisVec j⁆ = (a * D i b) • basisVec j - (b * D j a) • basisVec i`,
   canonically isomorphic to `LieRinehartAlgebra.Action A (commutingDerivAction hcomm)` via
   `GeneralizedWitt.equivAction`.
2. **Matrix-valued crossed homomorphism and Shen–Larsson functors** (Lem. 4.14, Cor. 4.15):
   `GeneralizedWitt.crossedHom` sends `w ↦ ∑ i, ∑ j, D i (w.coeff j) ⊗ₜ[R] Matrix.single i j 1`
   into `A ⊗[R] Matrix ι ι R`, inducing `GeneralizedWitt.shenLarssonLeftAction`,
   `GeneralizedWitt.shenLarssonBifunctor`, `GeneralizedWitt.shenLarssonNaturalFunctor`, and
   `GeneralizedWitt.shenLarssonTwistingFunctor`.
3. **Divergence `1`-cocycle** (`GeneralizedWitt.divMap`): the `R`-linear map
   `w ↦ ∑ i, D i (w.coeff i)` satisfies `divMap (a • w) = a * divMap w + ⁅w, a⁆` and
   `divMap ⁅w, z⁆ = ⁅w, divMap z⁆ - ⁅z, divMap w⁆`.
4. **Polynomial witness and matrix-entry extraction**: `mvPolyPderiv_comm`, `tensorMatrixEntry`,
   `tensorMatrixEntry_crossedHom`, and `GeneralizedWitt.mvPoly_crossedHom_ne_zero` over
   `[Nontrivial R]`.

All declarations in this module are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1908_02549.LieRinehartAlgebra.GeneralizedWitt`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.GeneralizedWitt.basisVec`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.GeneralizedWitt.lie_smul_basisVec`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.GeneralizedWitt.commutingDerivAction`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.GeneralizedWitt.equivAction`
- `Papers.arxiv_1908_02549.LieRinehartAlgebra.GeneralizedWitt.crossedHom`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.GeneralizedWitt.crossedHom_smul_basisVec`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.GeneralizedWitt.shenLarssonLeftAction`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.GeneralizedWitt.shenLarssonBifunctor`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.GeneralizedWitt.shenLarssonNaturalFunctor`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.GeneralizedWitt.shenLarssonTwistingFunctor`
- `Papers.arxiv_1908_02549.LieRinehartAlgebra.GeneralizedWitt.divMap`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.GeneralizedWitt.divMap_smul`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.GeneralizedWitt.divMap_lie`
- `Papers.arxiv_1908_02549.LieRinehartAlgebra.mvPolyPderiv_comm`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.tensorMatrixEntry`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.tensorMatrixEntry_crossedHom`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.GeneralizedWitt.mvPoly_crossedHom_ne_zero`

## Source correspondence

- Generalized Witt Lie–Rinehart algebra `𝒲_n(A, Δ)` (Sec. 4.4, ll. 1302–1315):
  `LieRinehartAlgebra.GeneralizedWitt`, `GeneralizedWitt.basisVec`,
  `GeneralizedWitt.lie_smul_basisVec`, `GeneralizedWitt.equivAction`.
- Lemma 4.14 (`\label{CH-GW}`, ll. 1319–1328): `GeneralizedWitt.crossedHom`,
  `GeneralizedWitt.crossedHom_apply`, `GeneralizedWitt.crossedHom_smul_basisVec`,
  `GeneralizedWitt.mvPoly_crossedHom_ne_zero`.
- Corollary 4.15 (`\label{cor:gw}`, ll. 1332–1337): `GeneralizedWitt.shenLarssonNaturalFunctor`,
  `GeneralizedWitt.shenLarssonBifunctor`, `GeneralizedWitt.shenLarssonTwistingFunctor`,
  `GeneralizedWitt.shenLarssonLeftAction`.
- Divergence map `div : 𝒲_n(A, Δ) → A` (Sec. 4.4, ll. 1355–1359): `GeneralizedWitt.divMap`,
  `GeneralizedWitt.divMap_smul_basisVec`, `GeneralizedWitt.divMap_smul`,
  `GeneralizedWitt.divMap_lie`.
-/

@[expose] public section

namespace Papers.arxiv_1908_02549

universe r u v w w₁ w₂

open CategoryTheory
open _root_.LieRinehartRing _root_.LieRinehartAlgebra _root_.LieAlgebra
open scoped TensorProduct _root_.LieRinehartAlgebra

namespace LieRinehartAlgebra

/-! ### 1. Generalized Witt Lie–Rinehart algebra `GeneralizedWitt` -/

/-- Carrier of the generalized Witt Lie–Rinehart algebra `𝒲_ι(A, D)` associated to pairwise
commuting `R`-derivations `D : ι → Derivation R A A` on a commutative `R`-algebra `A`. An element
`w` represents the formal `A`-linear combination `∑ i, w.coeff i • D i`. -/
@[ext] structure GeneralizedWitt {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {D : ι → Derivation R A A} (hcomm : ∀ i j, ⁅D i, D j⁆ = 0) where
  /-- Coordinate vector in `ι → A` giving the coefficients of `D i`. -/
  coeff : ι → A

namespace GeneralizedWitt

section BasicStructure
variable {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A]
  {D : ι → Derivation R A A} {hcomm : ∀ i j, ⁅D i, D j⁆ = 0}

/-- Plain bijection `GeneralizedWitt hcomm ≃ (ι → A)`. -/
def toFunEquiv : GeneralizedWitt hcomm ≃ (ι → A) :=
  ⟨coeff, GeneralizedWitt.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- Additive commutative group structure on `GeneralizedWitt hcomm` inherited from `ι → A`. -/
instance instAddCommGroup : AddCommGroup (GeneralizedWitt hcomm) := toFunEquiv.addCommGroup
/-- Module structure on `GeneralizedWitt hcomm` over any commutative ring `S` acting on `A`
(covering both `S = R` and `S = A` with zero instance diamonds when `R = A`). -/
instance instModule {S : Type*} [CommRing S] [Algebra S A] : Module S (GeneralizedWitt hcomm) :=
  AddEquiv.module S ⟨toFunEquiv, fun _ _ ↦ rfl⟩
/-- Scalar tower `IsScalarTower R A (GeneralizedWitt hcomm)`. -/
instance instIsScalarTower : IsScalarTower R A (GeneralizedWitt hcomm) :=
  ⟨fun r a w ↦ GeneralizedWitt.ext <| funext fun i ↦ smul_assoc r a (w.coeff i)⟩

@[simp, grind =] theorem coeff_zero (i : ι) : (0 : GeneralizedWitt hcomm).coeff i = 0 := rfl
@[simp, grind =] theorem coeff_add (w z : GeneralizedWitt hcomm) (i : ι) :
    (w + z).coeff i = w.coeff i + z.coeff i := rfl
@[simp, grind =] theorem coeff_sub (w z : GeneralizedWitt hcomm) (i : ι) :
    (w - z).coeff i = w.coeff i - z.coeff i := rfl
@[simp, grind =] theorem coeff_neg (w : GeneralizedWitt hcomm) (i : ι) :
    (-w).coeff i = -w.coeff i := rfl
@[simp, grind =] theorem coeff_smul (a : A) (w : GeneralizedWitt hcomm) (i : ι) :
    (a • w).coeff i = a * w.coeff i := rfl
@[simp, grind =] theorem coeff_smul_R (c : R) (w : GeneralizedWitt hcomm) (i : ι) :
    (c • w).coeff i = c • w.coeff i := rfl
@[simp, grind =] theorem coeff_sum {α : Type*} (s : Finset α) (f : α → GeneralizedWitt hcomm)
    (k : ι) : (∑ a ∈ s, f a).coeff k = ∑ a ∈ s, (f a).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Pairwise commutativity of the derivations `D i` evaluated on `a : A`. -/
theorem deriv_comm (hcomm : ∀ i j, ⁅D i, D j⁆ = 0) (i j : ι) (a : A) :
    D i (D j a) = D j (D i a) := by
  have h := Derivation.congr_fun (hcomm i j) a
  rw [Derivation.commutator_apply, zero_apply, sub_eq_zero] at h; exact h

/-- `A`-linear equivalence `GeneralizedWitt hcomm ≃ₗ[A] (ι → A)`. -/
def coeffLinearEquiv : GeneralizedWitt hcomm ≃ₗ[A] (ι → A) where
  toFun := coeff; invFun := GeneralizedWitt.mk; map_add' _ _ := rfl; map_smul' _ _ := rfl
  left_inv _ := rfl; right_inv _ := rfl
@[simp, grind =] theorem coeffLinearEquiv_apply (w : GeneralizedWitt hcomm) :
    coeffLinearEquiv w = w.coeff := rfl
@[simp, grind =] theorem coeffLinearEquiv_symm_apply (f : ι → A) :
    (coeffLinearEquiv (hcomm := hcomm)).symm f = ⟨f⟩ := rfl

section BasisVec
variable [DecidableEq ι]
/-- Standard `i`-th basis vector `D_i` of `GeneralizedWitt hcomm`, with `coeff = Pi.single i 1`. -/
def basisVec (i : ι) : GeneralizedWitt hcomm := ⟨Pi.single i (1 : A)⟩
/-- Definitional unfolding of `GeneralizedWitt.basisVec`. -/
theorem basisVec_def (i : ι) : basisVec (hcomm := hcomm) i = ⟨Pi.single i (1 : A)⟩ := rfl
@[simp, grind =] theorem coeff_basisVec (i j : ι) :
    (basisVec (hcomm := hcomm) i).coeff j = if j = i then 1 else 0 := by
  simp [basisVec, Pi.single_apply]
@[grind =] theorem coeff_smul_basisVec (a : A) (i j : ι) :
    (a • basisVec (hcomm := hcomm) i).coeff j = if j = i then a else 0 := by
  by_cases h : j = i <;> simp [h]
/-- Coordinate expansion `w = ∑ i, w.coeff i • basisVec i` in `GeneralizedWitt hcomm`. -/
theorem eq_sum_smul_basisVec [Fintype ι] (w : GeneralizedWitt hcomm) :
    w = ∑ i : ι, w.coeff i • basisVec (hcomm := hcomm) i := by
  ext k; rw [coeff_sum]; simp [Finset.sum_ite_eq]
end BasisVec

section LieRinehartStructure
variable [Fintype ι]

/-- Lie bracket on `GeneralizedWitt hcomm`:
`⁅w, z⁆.coeff k = ∑ i, (w.coeff i * D i (z.coeff k) - z.coeff i * D i (w.coeff k))`. -/
instance instBracket : Bracket (GeneralizedWitt hcomm) (GeneralizedWitt hcomm) where
  bracket w z := ⟨fun k ↦ ∑ i : ι, (w.coeff i * D i (z.coeff k) - z.coeff i * D i (w.coeff k))⟩
@[simp, grind =] theorem coeff_lie (w z : GeneralizedWitt hcomm) (k : ι) :
    ⁅w, z⁆.coeff k = ∑ i : ι, (w.coeff i * D i (z.coeff k) - z.coeff i * D i (w.coeff k)) := rfl

/-- Anchor action of `GeneralizedWitt hcomm` on `A`, sending `(w, a) ↦ ∑ i, w.coeff i * D i a`. -/
instance instBracketBase : Bracket (GeneralizedWitt hcomm) A where
  bracket w a := ∑ i : ι, w.coeff i * D i a
@[simp, grind =] theorem lie_base_apply (w : GeneralizedWitt hcomm) (a : A) :
    ⁅w, a⁆ = ∑ i : ι, w.coeff i * D i a := rfl

/-- Coordinate formula for `⁅w, z⁆` in terms of the anchor action on coordinates. -/
theorem coeff_lie_eq_anchor (w z : GeneralizedWitt hcomm) (k : ι) :
    ⁅w, z⁆.coeff k = ⁅w, z.coeff k⁆ - ⁅z, w.coeff k⁆ := by simp [Finset.sum_sub_distrib]

private lemma anchor_comm_apply (w z : GeneralizedWitt hcomm) (a : A) :
    ⁅⁅w, z⁆, a⁆ = ⁅w, ⁅z, a⁆⁆ - ⁅z, ⁅w, a⁆⁆ := by
  simp only [lie_base_apply, coeff_lie, map_sum, Derivation.leibniz, smul_eq_mul,
    Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib, mul_add, sub_mul]
  have hsub (f g : ι → ι → A) :
      (∑ i : ι, ∑ j : ι, (f i j - g i j)) = (∑ i : ι, ∑ j : ι, f i j) - ∑ i : ι, ∑ j : ι, g i j :=
    by simp_rw [Finset.sum_sub_distrib]
  have h1 (i j : ι) :
      (w.coeff i * (z.coeff j * D i (D j a)) + w.coeff i * (D j a * D i (z.coeff j))) -
        (z.coeff j * (w.coeff i * D j (D i a)) + z.coeff j * (D i a * D j (w.coeff i))) =
      w.coeff i * D i (z.coeff j) * D j a - z.coeff j * D j (w.coeff i) * D i a := by
    rw [deriv_comm hcomm i j a]; ring
  rw [Finset.sum_comm (f := fun i j ↦ w.coeff j * D j (z.coeff i) * D i a), ← hsub]
  calc ∑ i : ι, ∑ j : ι, (w.coeff i * D i (z.coeff j) * D j a -
          z.coeff j * D j (w.coeff i) * D i a)
      = ∑ i : ι, ∑ j : ι,
          ((w.coeff i * (z.coeff j * D i (D j a)) + w.coeff i * (D j a * D i (z.coeff j))) -
            (z.coeff j * (w.coeff i * D j (D i a)) + z.coeff j * (D i a * D j (w.coeff i)))) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (h1 i j).symm
    _ = (∑ i : ι, ∑ j : ι,
          (w.coeff i * (z.coeff j * D i (D j a)) + w.coeff i * (D j a * D i (z.coeff j)))) -
        (∑ i : ι, ∑ j : ι,
          (z.coeff j * (w.coeff i * D j (D i a)) + z.coeff j * (D i a * D j (w.coeff i)))) :=
        hsub _ _
    _ = _ := by
        rw [Finset.sum_comm (f := fun i j ↦
          z.coeff j * (w.coeff i * D j (D i a)) + z.coeff j * (D i a * D j (w.coeff i)))]

/-- `LieRing` instance on `GeneralizedWitt hcomm`. -/
instance instLieRing : LieRing (GeneralizedWitt hcomm) where
  add_lie w₁ w₂ z := GeneralizedWitt.ext <| funext fun k ↦ by
    simp only [coeff_lie, coeff_add, map_add, add_mul, mul_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  lie_add w z₁ z₂ := GeneralizedWitt.ext <| funext fun k ↦ by
    simp only [coeff_lie, coeff_add, map_add, add_mul, mul_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  lie_self w := GeneralizedWitt.ext <| funext fun k ↦ by simp [coeff_lie]
  leibniz_lie u v w := GeneralizedWitt.ext <| funext fun k ↦ by
    simp only [coeff_lie_eq_anchor, coeff_add]
    rw [anchor_comm_apply u v (w.coeff k), anchor_comm_apply u w (v.coeff k),
      anchor_comm_apply v w (u.coeff k)]
    simp only [lie_base_apply, map_sub, mul_sub, Finset.sum_sub_distrib]; ring

/-- `LieAlgebra R` instance on `GeneralizedWitt hcomm`. -/
instance instLieAlgebra : LieAlgebra R (GeneralizedWitt hcomm) where
  lie_smul c w z := GeneralizedWitt.ext <| funext fun k ↦ by
    simp only [coeff_lie, coeff_smul_R, Derivation.map_smul, Finset.smul_sum, smul_sub,
      mul_smul_comm, smul_mul_assoc]

/-- `LieRingModule (GeneralizedWitt hcomm) A` instance via the anchor action. -/
instance instLieRingModule : LieRingModule (GeneralizedWitt hcomm) A where
  add_lie w₁ w₂ a := by simp only [lie_base_apply, coeff_add, add_mul, Finset.sum_add_distrib]
  lie_add w a b := by simp only [lie_base_apply, map_add, mul_add, Finset.sum_add_distrib]
  leibniz_lie w z a := by rw [anchor_comm_apply, sub_add_cancel]

/-- `LieModule R (GeneralizedWitt hcomm) A` instance. -/
instance instLieModule : LieModule R (GeneralizedWitt hcomm) A where
  smul_lie c w a := by simp only [lie_base_apply, coeff_smul_R, smul_mul_assoc, Finset.smul_sum]
  lie_smul c w a := by
    simp only [lie_base_apply, Derivation.map_smul, mul_smul_comm, Finset.smul_sum]

/-- `LieRinehartRing A (GeneralizedWitt hcomm)` instance. -/
instance instLieRinehartRing : _root_.LieRinehartRing A (GeneralizedWitt hcomm) where
  lie_smul_eq_mul' a b w := by simp only [lie_base_apply, coeff_smul, mul_assoc, ← Finset.mul_sum]
  leibniz_mul_right' w a b := by
    simp only [lie_base_apply, Derivation.leibniz, smul_eq_mul, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum, Finset.sum_mul]
    congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ by ring
  leibniz_smul_right' w z a := GeneralizedWitt.ext <| funext fun k ↦ by
    simp only [coeff_lie_eq_anchor, coeff_add, coeff_smul, lie_base_apply, Derivation.leibniz,
      smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_sub]
    have h1 : ∑ i : ι, w.coeff i * (a * D i (z.coeff k)) =
        a * ∑ i : ι, w.coeff i * D i (z.coeff k) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h2 : ∑ i : ι, w.coeff i * (z.coeff k * D i a) =
        ∑ i : ι, w.coeff i * D i a * z.coeff k :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    have h3 : ∑ i : ι, a * z.coeff i * D i (w.coeff k) =
        a * ∑ i : ι, z.coeff i * D i (w.coeff k) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h1, h2, h3]; ring

/-- `LieRinehartAlgebra R A (GeneralizedWitt hcomm)` instance. -/
instance instLieRinehartAlgebra : _root_.LieRinehartAlgebra R A (GeneralizedWitt hcomm) where

@[grind =] theorem lie_apply_smul_basisVec [DecidableEq ι] (a b : A) (i : ι) :
    ⁅a • basisVec (hcomm := hcomm) i, b⁆ = a * D i b := by simp [lie_base_apply]
@[grind =] theorem lie_apply_basisVec [DecidableEq ι] (i : ι) (b : A) :
    ⁅basisVec (hcomm := hcomm) i, b⁆ = D i b := by simp [lie_base_apply]
/-- Bracket `[a • D_i, b • D_j] = (a * D_i b) • D_j - (b * D_j a) • D_i` in `GeneralizedWitt`. -/
@[grind =] theorem lie_smul_basisVec [DecidableEq ι] (a b : A) (i j : ι) :
    ⁅a • basisVec (hcomm := hcomm) i, b • basisVec (hcomm := hcomm) j⁆ =
      (a * D i b) • basisVec (hcomm := hcomm) j - (b * D j a) • basisVec (hcomm := hcomm) i := by
  ext k; simp only [coeff_lie, coeff_smul_basisVec, coeff_sub]
  by_cases hkj : k = j <;> by_cases hki : k = i <;> simp [hkj, hki, apply_ite (D _), mul_ite]
@[simp, grind =] theorem lie_basisVec [DecidableEq ι] (i j : ι) :
    ⁅basisVec (hcomm := hcomm) i, basisVec (hcomm := hcomm) j⁆ = 0 := by
  simpa using lie_smul_basisVec (hcomm := hcomm) (1 : A) (1 : A) i j
end LieRinehartStructure
end BasicStructure

/-! ### 2. Identification with the transformation Lie–Rinehart algebra `Action A α` -/

section ActionIdentification
attribute [local instance 100] LieRing.ofAssociativeRing
variable {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A] [Fintype ι] [DecidableEq ι]
  {D : ι → Derivation R A A} (hcomm : ∀ i j, ⁅D i, D j⁆ = 0)

private lemma deriv_sum_apply {α : Type*} (s : Finset α) (f : α → Derivation R A A) (a : A) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

/-- Abelian Lie `R`-algebra homomorphism `(ι → R) →ₗ⁅R⁆ Derivation R A A` sending
`v ↦ ∑ i, v i • D i` (where `ι → R` carries the pointwise commutative ring commutator bracket). -/
def commutingDerivAction : (ι → R) →ₗ⁅R⁆ Derivation R A A where
  toFun v := ∑ i : ι, v i • D i
  map_add' u v := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, RingHom.id_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_smul c (v i) (D i)
  map_lie' {u v} := by
    have huv : ⁅u, v⁆ = 0 := by ext i; simp [Ring.lie_def, mul_comm]
    rw [huv]; ext a
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_apply,
      Derivation.commutator_apply, deriv_sum_apply, smul_apply, map_sum, Derivation.map_smul,
      Finset.smul_sum]
    rw [Finset.sum_comm (f := fun i j ↦ u i • v j • D j (D i a)), ← Finset.sum_sub_distrib]
    refine (Finset.sum_eq_zero fun i _ ↦ ?_).symm
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [deriv_comm hcomm j i a, smul_comm (v i) (u j), sub_self]

omit [DecidableEq ι] in
@[simp, grind =] theorem commutingDerivAction_apply (v : ι → R) (a : A) :
    commutingDerivAction hcomm v a = ∑ i : ι, v i • D i a := by
  change (∑ i : ι, v i • D i) a = _; rw [deriv_sum_apply]; rfl

/-- Lie `R`-algebra hom `(ι → R) →ₗ⁅R⁆ GeneralizedWitt hcomm` sending `v ↦ ∑ i, v i • D_i`. -/
def piToGeneralizedWitt : (ι → R) →ₗ⁅R⁆ GeneralizedWitt hcomm where
  toFun v := ∑ i : ι, v i • basisVec (hcomm := hcomm) i
  map_add' u v := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, RingHom.id_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_smul c (v i) _
  map_lie' {u v} := by
    have huv : ⁅u, v⁆ = 0 := by ext i; simp [Ring.lie_def, mul_comm]
    rw [huv]
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, sum_lie, lie_sum, smul_lie,
      lie_smul, lie_basisVec, smul_zero]

@[simp, grind =] theorem coeff_piToGeneralizedWitt (v : ι → R) (k : ι) :
    (piToGeneralizedWitt hcomm v).coeff k = algebraMap R A (v k) := by
  simp [piToGeneralizedWitt, coeff_sum, Algebra.smul_def]

/-- Canonical base-preserving Lie–Rinehart equivalence
`GeneralizedWitt hcomm ≃ₗ⁅AlgEquiv.refl⁆ Action A (commutingDerivAction hcomm)` identifying the
coordinate-free tensor model `A ⊗[R] Δ` with the coordinate model `GeneralizedWitt hcomm`. -/
noncomputable def equivAction :
    GeneralizedWitt hcomm ≃ₗ⁅(AlgEquiv.refl : A ≃ₐ[R] A)⁆
      _root_.LieRinehartAlgebra.Action A (commutingDerivAction hcomm) :=
  let toW : _root_.LieRinehartAlgebra.Action A (commutingDerivAction hcomm) →ₗ⁅AlgHom.id R A⁆
      GeneralizedWitt hcomm :=
    _root_.LieRinehartAlgebra.Action.liftHom (piToGeneralizedWitt hcomm) fun v a ↦ by
      simp [lie_base_apply, coeff_piToGeneralizedWitt, Algebra.smul_def]
  let fromW : GeneralizedWitt hcomm →
      _root_.LieRinehartAlgebra.Action A (commutingDerivAction hcomm) :=
    fun w ↦ ∑ i : ι, _root_.LieRinehartAlgebra.Action.tmul (α := commutingDerivAction hcomm)
      (w.coeff i) (Pi.single i (1 : R))
  have hleft : Function.LeftInverse fromW toW := fun u ↦ by
    induction u using _root_.LieRinehartAlgebra.Action.induction_on with
    | tmul_mem a v =>
      change ∑ i : ι, _root_.LieRinehartAlgebra.Action.tmul (α := commutingDerivAction hcomm)
          ((a • piToGeneralizedWitt hcomm v).coeff i) (Pi.single i (1 : R)) =
        _root_.LieRinehartAlgebra.Action.tmul a v
      have hv : v = ∑ i : ι, v i • Pi.single i (1 : R) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hv]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [coeff_smul, coeff_piToGeneralizedWitt, map_smul, mul_comm a, ← Algebra.smul_def]
      exact (_root_.LieRinehartAlgebra.Action.ext (TensorProduct.smul_tmul' (R := R) (v i) a
        (Pi.single (M := fun _ : ι ↦ R) i (1 : R)))).symm
    | add u₁ u₂ ih₁ ih₂ =>
      change fromW (toW (u₁ + u₂)) = u₁ + u₂
      have hadd (w₁ w₂ : GeneralizedWitt hcomm) : fromW (w₁ + w₂) = fromW w₁ + fromW w₂ := by
        simp [fromW, map_add, Finset.sum_add_distrib]
      rw [_root_.LieRinehartAlgebra.Hom.map_add, hadd, ih₁, ih₂]
  have hright : Function.RightInverse fromW toW := fun w ↦ by
    change toW (∑ i : ι, _root_.LieRinehartAlgebra.Action.tmul (w.coeff i)
      (Pi.single i (1 : R))) = w
    rw [map_sum]; ext k
    simp [toW, coeff_sum, _root_.LieRinehartAlgebra.Action.liftHom_tmul, coeff_smul,
      coeff_piToGeneralizedWitt, Pi.single_apply, apply_ite (algebraMap R A)]
  (_root_.LieRinehartAlgebra.Equiv.ofBijective toW ⟨hleft.injective, hright.surjective⟩).symm

@[simp, grind =] theorem equivAction_symm_tmul (a : A) (v : ι → R) :
    (equivAction hcomm).symm (_root_.LieRinehartAlgebra.Action.tmul a v) =
      a • piToGeneralizedWitt hcomm v := rfl
@[simp, grind =] theorem equivAction_apply (w : GeneralizedWitt hcomm) :
    equivAction hcomm w =
      ∑ i : ι, _root_.LieRinehartAlgebra.Action.tmul (α := commutingDerivAction hcomm)
        (w.coeff i) (Pi.single i (1 : R)) := by
  refine (((equivAction hcomm).toLieEquiv.symm_apply_eq).mp ?_).symm
  rw [map_sum]; ext k; rw [coeff_sum]
  have h1 (i : ι) : ((equivAction hcomm).toLieEquiv.symm
      (_root_.LieRinehartAlgebra.Action.tmul (α := commutingDerivAction hcomm)
        (w.coeff i) (Pi.single i (1 : R)))).coeff k =
      (w.coeff i • piToGeneralizedWitt hcomm (Pi.single i (1 : R))).coeff k := rfl
  simp_rw [h1]
  simp [coeff_piToGeneralizedWitt, Pi.single_apply, apply_ite (algebraMap R A)]
end ActionIdentification

/-! ### 3. Crossed homomorphism `GeneralizedWitt → A ⊗[R] Matrix ι ι R` and Shen–Larsson functors -/

section WittCrossedHom
attribute [local instance 100] LieRing.ofAssociativeRing
variable {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A] [Fintype ι] [DecidableEq ι]
  {D : ι → Derivation R A A} (hcomm : ∀ i j, ⁅D i, D j⁆ = 0)

/-- Underlying `R`-linear map `w ↦ ∑ i, ∑ j, D i (w.coeff j) ⊗ₜ[R] Matrix.single i j 1` for
`GeneralizedWitt.crossedHom`. -/
def crossedHomLinear : GeneralizedWitt hcomm →ₗ[R] A ⊗[R] Matrix ι ι R where
  toFun w := ∑ i : ι, ∑ j : ι, D i (w.coeff j) ⊗ₜ[R] Matrix.single i j (1 : R)
  map_add' w z := by simp only [coeff_add, map_add, TensorProduct.add_tmul, Finset.sum_add_distrib]
  map_smul' c w := by
    simp only [coeff_smul_R, Derivation.map_smul, TensorProduct.smul_tmul', Finset.smul_sum,
      RingHom.id_apply]

@[simp, grind =] theorem crossedHomLinear_apply (w : GeneralizedWitt hcomm) :
    crossedHomLinear hcomm w = ∑ i : ι, ∑ j : ι, D i (w.coeff j) ⊗ₜ[R] Matrix.single i j (1 : R) :=
  rfl

/-- Canonical matrix-valued crossed homomorphism `H : GeneralizedWitt hcomm → A ⊗[R] Matrix ι ι R`
sending `w ↦ ∑ i, ∑ j, D i (w.coeff j) ⊗ₜ Matrix.single i j 1`. -/
def crossedHom :
    _root_.LieAlgebra.CrossedHom
      (scalarLieAction R A (GeneralizedWitt hcomm) (Matrix ι ι R)).toLieHom where
  toLinearMap := crossedHomLinear hcomm
  map_lie_crossed' w z := by
    change ∑ i : ι, ∑ j : ι, D i (⁅w, z⁆.coeff j) ⊗ₜ[R] Matrix.single i j (1 : R) =
      scalarLieAction R A (GeneralizedWitt hcomm) (Matrix ι ι R) w
          (∑ i : ι, ∑ j : ι, D i (z.coeff j) ⊗ₜ[R] Matrix.single i j (1 : R)) -
        scalarLieAction R A (GeneralizedWitt hcomm) (Matrix ι ι R) z
          (∑ i : ι, ∑ j : ι, D i (w.coeff j) ⊗ₜ[R] Matrix.single i j (1 : R)) +
        ⁅∑ i : ι, ∑ j : ι, D i (w.coeff j) ⊗ₜ[R] Matrix.single i j (1 : R),
          ∑ p : ι, ∑ q : ι, D p (z.coeff q) ⊗ₜ[R] Matrix.single p q (1 : R)⁆
    have hact (u v : GeneralizedWitt hcomm) :
        scalarLieAction R A (GeneralizedWitt hcomm) (Matrix ι ι R) u
            (∑ i : ι, ∑ j : ι, D i (v.coeff j) ⊗ₜ[R] Matrix.single i j (1 : R)) =
          ∑ i : ι, ∑ j : ι, (∑ p : ι, u.coeff p * D i (D p (v.coeff j))) ⊗ₜ[R]
            Matrix.single i j (1 : R) := by
      simp only [map_sum, scalarLieAction_tmul, lie_base_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ congrArg (· ⊗ₜ _) ?_
      exact Finset.sum_congr rfl fun p _ ↦ by rw [deriv_comm hcomm p i]
    have hmul (f g : ι → ι → A) :
        ∑ p : ι, ∑ q : ι, ∑ i : ι, ∑ j : ι,
            (f i j * g p q) ⊗ₜ[R] (Matrix.single i j (1 : R) * Matrix.single p q (1 : R)) =
          ∑ i : ι, ∑ q : ι, (∑ j : ι, f i j * g j q) ⊗ₜ[R] Matrix.single i q (1 : R) := by
      have hswap (p q : ι) :
          ∑ i : ι, ∑ j : ι, (f i j * g p q) ⊗ₜ[R]
              (Matrix.single i j (1 : R) * Matrix.single p q (1 : R)) =
            ∑ i : ι, (f i p * g p q) ⊗ₜ[R] Matrix.single i q (1 : R) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single p]
        · rw [Matrix.single_mul_single_same, mul_one]
        · intro j _ hjp
          have h0 : Matrix.single i j (1 : R) * Matrix.single p q (1 : R) = 0 :=
            Matrix.single_mul_single_of_ne (c := (1 : R)) i j p hjp (1 : R)
          rw [h0, TensorProduct.tmul_zero]
        · intro hp; exact (hp (Finset.mem_univ p)).elim
      simp_rw [hswap]
      rw [Finset.sum_comm (f := fun p q ↦ ∑ i : ι, (f i p * g p q) ⊗ₜ[R] Matrix.single i q (1 : R))]
      simp_rw [Finset.sum_comm (f := fun p i ↦ (f i p * g p _) ⊗ₜ[R] Matrix.single i _ (1 : R))]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun q _ ↦
        (TensorProduct.sum_tmul _ _ _).symm
    have hmul' (f g : ι → ι → A) :
        ∑ p : ι, ∑ q : ι, ∑ i : ι, ∑ j : ι,
            (f i j * g p q) ⊗ₜ[R] (Matrix.single p q (1 : R) * Matrix.single i j (1 : R)) =
          ∑ p : ι, ∑ j : ι, (∑ q : ι, g p q * f q j) ⊗ₜ[R] Matrix.single p j (1 : R) := by
      have hswap (p q : ι) :
          ∑ i : ι, ∑ j : ι, (f i j * g p q) ⊗ₜ[R]
              (Matrix.single p q (1 : R) * Matrix.single i j (1 : R)) =
            ∑ j : ι, (g p q * f q j) ⊗ₜ[R] Matrix.single p j (1 : R) := by
        rw [Finset.sum_eq_single q]
        · exact Finset.sum_congr rfl fun j _ ↦ by
            rw [Matrix.single_mul_single_same, mul_one, mul_comm]
        · intro i _ hiq
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have h0 : Matrix.single p q (1 : R) * Matrix.single i j (1 : R) = 0 :=
            Matrix.single_mul_single_of_ne (c := (1 : R)) p q i hiq.symm (1 : R)
          rw [h0, TensorProduct.tmul_zero]
        · intro hq; exact (hq (Finset.mem_univ q)).elim
      simp_rw [hswap]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ (TensorProduct.sum_tmul _ _ _).symm
    have hbrack :
        ⁅∑ i : ι, ∑ j : ι, D i (w.coeff j) ⊗ₜ[R] Matrix.single i j (1 : R),
          ∑ p : ι, ∑ q : ι, D p (z.coeff q) ⊗ₜ[R] Matrix.single p q (1 : R)⁆ =
        ∑ i : ι, ∑ j : ι,
          (∑ p : ι, (D i (w.coeff p) * D p (z.coeff j) - D i (z.coeff p) * D p (w.coeff j))) ⊗ₜ[R]
            Matrix.single i j (1 : R) := by
      simp only [sum_lie, lie_sum, _root_.LieAlgebra.ExtendScalars.bracket_tmul,
        Ring.lie_def, TensorProduct.tmul_sub, Finset.sum_sub_distrib]
      rw [hmul (fun i j ↦ D i (w.coeff j)) (fun p q ↦ D p (z.coeff q)),
        hmul' (fun i j ↦ D i (w.coeff j)) (fun p q ↦ D p (z.coeff q)), ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [← TensorProduct.sub_tmul, ← Finset.sum_sub_distrib]
    rw [hact w z, hact z w, hbrack, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← TensorProduct.sub_tmul, ← TensorProduct.add_tmul]; congr 1
    simp only [coeff_lie, map_sum, map_sub, Derivation.leibniz, smul_eq_mul,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
/-- Definitional unfolding of `GeneralizedWitt.crossedHom` as `crossedHomLinear`. -/
theorem crossedHom_def : (crossedHom hcomm).toLinearMap = crossedHomLinear hcomm := rfl
/-- Coordinate formula `crossedHom hcomm w = ∑ i, ∑ j, D i (w.coeff j) ⊗ₜ Matrix.single i j 1`. -/
@[simp, grind =] theorem crossedHom_apply (w : GeneralizedWitt hcomm) :
    crossedHom hcomm w = ∑ i : ι, ∑ j : ι, D i (w.coeff j) ⊗ₜ[R] Matrix.single i j (1 : R) := rfl
/-- Evaluation of `GeneralizedWitt.crossedHom` on `a • basisVec j`. -/
@[grind =] theorem crossedHom_smul_basisVec (a : A) (j : ι) :
    crossedHom hcomm (a • basisVec (hcomm := hcomm) j) =
      ∑ i : ι, D i a ⊗ₜ[R] Matrix.single i j (1 : R) := by
  rw [crossedHom_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj; simp [hkj]
  · intro hj; exact (hj (Finset.mem_univ j)).elim
@[grind =] theorem crossedHom_basisVec (j : ι) :
    crossedHom hcomm (basisVec (hcomm := hcomm) j) = 0 := by
  simpa using crossedHom_smul_basisVec hcomm (1 : A) j
end WittCrossedHom

section WittFunctors
attribute [local instance 100] LieRing.ofAssociativeRing
variable {R : Type r} {A : Type u} {ι : Type v} [CommRing R] [CommRing A] [Algebra R A]
  [Fintype ι] [DecidableEq ι] {D : ι → Derivation R A A} (hcomm : ∀ i j, ⁅D i, D j⁆ = 0)

/-- Left module category action of `LieModCat.{r} R (Matrix ι ι R)` on
`WRepCat.{max r w} R A (GeneralizedWitt hcomm)` induced by `GeneralizedWitt.crossedHom`. -/
@[instance_reducible] noncomputable def shenLarssonLeftAction :
    MonoidalCategory.MonoidalLeftAction
      (LieModCat.{r} R (Matrix ι ι R))
      (WRepCat.{max r w} R A (GeneralizedWitt hcomm)) :=
  LieRinehartAlgebra.shenLarssonLeftAction (crossedHom hcomm)

/-- Generalized Shen–Larsson bifunctor on `LieModCat (Matrix ι ι R) × WRepCat (GeneralizedWitt)`. -/
def shenLarssonBifunctor :
    LieModCat.{w₁} R (Matrix ι ι R) ×
      WRepCat.{max w₁ w₂} R A (GeneralizedWitt hcomm) ⥤
        WRepCat.{max w₁ w₂} R A (GeneralizedWitt hcomm) :=
  LieRinehartAlgebra.shenLarssonBifunctor (crossedHom hcomm)
/-- Definitional unfolding of `GeneralizedWitt.shenLarssonBifunctor`. -/
theorem shenLarssonBifunctor_def :
    shenLarssonBifunctor.{r, u, v, w₁, w₂} hcomm =
      LieRinehartAlgebra.shenLarssonBifunctor (crossedHom hcomm) := rfl
@[simp, grind =] theorem shenLarssonBifunctor_obj
    (V : LieModCat.{w₁} R (Matrix ι ι R))
    (M : WRepCat.{max w₁ w₂} R A (GeneralizedWitt hcomm)) :
    (shenLarssonBifunctor.{r, u, v, w₁, w₂} hcomm).obj (V, M) =
      WRepCat.of (M.rep.shenLarsson (crossedHom hcomm) V) := rfl

/-- Natural Shen–Larsson functor `LieModCat.{w} R (Matrix ι ι R) ⥤
WRepCat.{max w u} R A (GeneralizedWitt hcomm)`. -/
def shenLarssonNaturalFunctor :
    LieModCat.{w} R (Matrix ι ι R) ⥤ WRepCat.{max w u} R A (GeneralizedWitt hcomm) :=
  LieRinehartAlgebra.shenLarssonNaturalFunctor (crossedHom hcomm)
/-- Definitional unfolding of `GeneralizedWitt.shenLarssonNaturalFunctor`. -/
theorem shenLarssonNaturalFunctor_def :
    shenLarssonNaturalFunctor.{r, u, v, w} hcomm =
      LieRinehartAlgebra.shenLarssonNaturalFunctor (crossedHom hcomm) := rfl
@[simp, grind =] theorem shenLarssonNaturalFunctor_obj
    (V : LieModCat.{w} R (Matrix ι ι R)) :
    (shenLarssonNaturalFunctor.{r, u, v, w} hcomm).obj V =
      WRepCat.of ((WeakRep.natural R A (GeneralizedWitt hcomm)).shenLarsson (crossedHom hcomm) V) :=
  rfl

/-- Shen–Larsson twisting endofunctor on `WRepCat (GeneralizedWitt hcomm)` for a fixed
`Matrix ι ι R`-module `V`. -/
def shenLarssonTwistingFunctor (V : LieModCat.{w₁} R (Matrix ι ι R)) :
    WRepCat.{max w₁ w₂} R A (GeneralizedWitt hcomm) ⥤
      WRepCat.{max w₁ w₂} R A (GeneralizedWitt hcomm) :=
  LieRinehartAlgebra.shenLarssonTwistingFunctor (crossedHom hcomm) V
/-- Definitional unfolding of `GeneralizedWitt.shenLarssonTwistingFunctor`. -/
theorem shenLarssonTwistingFunctor_def (V : LieModCat.{w₁} R (Matrix ι ι R)) :
    shenLarssonTwistingFunctor.{r, u, v, w₁, w₂} hcomm V =
      LieRinehartAlgebra.shenLarssonTwistingFunctor (crossedHom hcomm) V := rfl
@[simp, grind =] theorem shenLarssonTwistingFunctor_obj
    (V : LieModCat.{w₁} R (Matrix ι ι R))
    (M : WRepCat.{max w₁ w₂} R A (GeneralizedWitt hcomm)) :
    (shenLarssonTwistingFunctor.{r, u, v, w₁, w₂} hcomm V).obj M =
      WRepCat.of (M.rep.shenLarsson (crossedHom hcomm) V) := rfl
end WittFunctors

/-! ### 4. Divergence `1`-cocycle `GeneralizedWitt.divMap` -/

section Divergence
variable {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A] [Fintype ι]
  {D : ι → Derivation R A A} (hcomm : ∀ i j, ⁅D i, D j⁆ = 0)

/-- Divergence `R`-linear map `GeneralizedWitt hcomm →ₗ[R] A` sending `w ↦ ∑ i, D i (w.coeff i)`. -/
def divMap : GeneralizedWitt hcomm →ₗ[R] A where
  toFun w := ∑ i : ι, D i (w.coeff i)
  map_add' w z := by simp only [coeff_add, map_add, Finset.sum_add_distrib]
  map_smul' c w := by
    simp only [coeff_smul_R, Derivation.map_smul, Finset.smul_sum, RingHom.id_apply]

@[simp, grind =] theorem divMap_apply (w : GeneralizedWitt hcomm) :
    divMap hcomm w = ∑ i : ι, D i (w.coeff i) := rfl
@[grind =] theorem divMap_smul_basisVec [DecidableEq ι] (a : A) (i : ι) :
    divMap hcomm (a • basisVec (hcomm := hcomm) i) = D i a := by
  rw [divMap_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Leibniz formula `divMap (a • w) = a * divMap w + ⁅w, a⁆`. -/
theorem divMap_smul (a : A) (w : GeneralizedWitt hcomm) :
    divMap hcomm (a • w) = a * divMap hcomm w + ⁅w, a⁆ := by
  simp only [divMap_apply, coeff_smul, lie_base_apply, Derivation.leibniz, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]

/-- The divergence map is a `1`-cocycle: `divMap ⁅w, z⁆ = ⁅w, divMap z⁆ - ⁅z, divMap w⁆`. -/
theorem divMap_lie (w z : GeneralizedWitt hcomm) :
    divMap hcomm ⁅w, z⁆ = ⁅w, divMap hcomm z⁆ - ⁅z, divMap hcomm w⁆ := by
  simp only [divMap_apply, coeff_lie, lie_base_apply, map_sum, map_sub, Derivation.leibniz,
    smul_eq_mul, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_add_distrib]
  have hcancel :
      ∑ i : ι, ∑ j : ι, D i (z.coeff j) * D j (w.coeff i) =
        ∑ i : ι, ∑ j : ι, D i (w.coeff j) * D j (z.coeff i) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hswap1 :
      ∑ j : ι, ∑ i : ι, w.coeff i * D j (D i (z.coeff j)) =
        ∑ i : ι, ∑ j : ι, w.coeff i * D i (D j (z.coeff j)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [deriv_comm hcomm j i]
  have hswap2 :
      ∑ j : ι, ∑ i : ι, z.coeff i * D j (D i (w.coeff j)) =
        ∑ i : ι, ∑ j : ι, z.coeff i * D i (D j (w.coeff j)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [deriv_comm hcomm j i]
  rw [hswap1, hswap2, Finset.sum_comm (f := fun j i ↦ D i (z.coeff j) * D j (w.coeff i)),
    Finset.sum_comm (f := fun j i ↦ D i (w.coeff j) * D j (z.coeff i)), hcancel]; ring
end Divergence
end GeneralizedWitt

/-! ### 5. Matrix-entry extraction and `[Nontrivial R]` polynomial witness -/

section MatrixEntryAndWitness
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Partial derivatives on `MvPolynomial σ R` pairwise commute in `Derivation R _ _`. -/
theorem mvPolyPderiv_comm (R σ : Type*) [CommRing R] (i j : σ) :
    ⁅MvPolynomial.pderiv (R := R) (σ := σ) i, MvPolynomial.pderiv (R := R) (σ := σ) j⁆ = 0 := by
  ext p; rw [Derivation.commutator_apply, zero_apply, MvPolynomial.pderiv_comm, sub_self]

/-- `R`-linear projection `A ⊗[R] Matrix ι ι R →ₗ[R] A` extracting the `(i, j)` matrix entry
via `a ⊗ₜ M ↦ M i j • a`. -/
def tensorMatrixEntry {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (i j : ι) : A ⊗[R] Matrix ι ι R →ₗ[R] A :=
  TensorProduct.lift <| LinearMap.mk₂ R
    (fun a M ↦ M i j • a)
    (fun _ _ _ ↦ smul_add _ _ _)
    (fun _ _ _ ↦ smul_comm _ _ _)
    (fun _ _ _ ↦ add_smul _ _ _)
    (fun c a M ↦ by change (c * M i j) • a = c • M i j • a; rw [mul_smul])

@[simp, grind =] theorem tensorMatrixEntry_tmul {R A ι : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (i j : ι) (a : A) (M : Matrix ι ι R) :
    tensorMatrixEntry i j (a ⊗ₜ[R] M) = M i j • a := rfl

/-- Extracting the `(i, j)` matrix entry of `GeneralizedWitt.crossedHom hcomm w` yields
`D i (w.coeff j)`. -/
@[grind =] theorem tensorMatrixEntry_crossedHom {R A ι : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [Fintype ι] [DecidableEq ι] {D : ι → Derivation R A A}
    (hcomm : ∀ i j, ⁅D i, D j⁆ = 0) (w : GeneralizedWitt hcomm) (i j : ι) :
    tensorMatrixEntry i j (GeneralizedWitt.crossedHom hcomm w) = D i (w.coeff j) := by
  rw [GeneralizedWitt.crossedHom_apply, map_sum, Finset.sum_eq_single i]
  · rw [map_sum, Finset.sum_eq_single j]
    · simp [tensorMatrixEntry_tmul]
    · intro k _ hkj; simp [tensorMatrixEntry_tmul, hkj]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  · intro k _ hki
    rw [map_sum]
    exact Finset.sum_eq_zero fun l _ ↦ by simp [tensorMatrixEntry_tmul, hki]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Over `[Nontrivial R]`, `GeneralizedWitt.crossedHom` on `MvPolynomial (Fin 2) R` is nonzero. -/
theorem GeneralizedWitt.mvPoly_crossedHom_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    GeneralizedWitt.crossedHom (mvPolyPderiv_comm R (Fin 2)) ≠ 0 := by
  intro h0
  let w : GeneralizedWitt (mvPolyPderiv_comm R (Fin 2)) :=
    (MvPolynomial.X (R := R) (0 : Fin 2)) • GeneralizedWitt.basisVec (0 : Fin 2)
  have h1 := congrArg (tensorMatrixEntry (0 : Fin 2) (0 : Fin 2))
    (congrArg (fun H : _root_.LieAlgebra.CrossedHom _ ↦ H w) h0)
  rw [tensorMatrixEntry_crossedHom, _root_.LieAlgebra.CrossedHom.zero_apply, map_zero] at h1
  simp [w] at h1
end MatrixEntryAndWitness

end LieRinehartAlgebra
end Papers.arxiv_1908_02549

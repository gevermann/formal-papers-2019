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

public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.Killing
public import Papers.arxiv_1908_02549.Deformation
public import TauCeti.Algebra.Lie.AffineLine

import Mathlib.Algebra.Lie.CartanCriterion
import TauCeti.Algebra.Lie.GeneralLinear.Radical
import TauCeti.Algebra.Lie.Sl2.Basic
import TauCeti.Algebra.Lie.Sl2.JacobsonMorozov

/-!
# Nijenhuis Element Examples and Semisimple Rigidity

Formalization of Section 5.3 (Part 2, Examples 5.16–5.18) of Y. Pei, Y. Sheng, R. Tang, and
K. Zhao, *Actions of monoidal categories and representations of Cartan type Lie algebras*
(`arXiv:1908.02549v3`, ll. 1892–1954), proved under standard Lean axioms over an arbitrary
commutative ring `R` (and over `[Field K] [CharZero K]` for Killing/semisimple rigidity):

1. **2-step nilpotent and Heisenberg Lie algebras**: `lowerCentralSeries_two_eq_bot_iff`,
   `nijenhuisSet_eq_univ_of_twoStepNilpotent`, `nijenhuisSet_eq_univ_of_lowerCentralSeries_two`,
   and `nijenhuisSet_heisenberg_eq_univ`.
2. **2D non-abelian Lie algebra `TauCeti.LieAlgebra.AffineLine R`**: `affineLineEnd`,
   `isCrossedHom_ad_affineLineEnd_iff`, Cases (i) and (ii) (`affineLineCrossedHomCaseI`,
   `isNijenhuisElem_affineLineCaseI_iff`, `affineLineCrossedHomCaseII`,
   `isNijenhuisElem_affineLineCaseII_iff`), plus positive and negative witnesses for linear
   deformations, triviality, and Nijenhuis elements.
3. **Characteristic-`0` Killing/semisimple rigidity**:
   `eq_zero_of_lie_ad_eq_zero_of_isKilling`, `nijenhuisSet_eq_singleton_zero_of_isKilling`,
   `nijenhuisSet_eq_singleton_zero_of_isSemisimple`, and concrete `sl (Fin 2) ℚ` witnesses.

## Main declarations

- `LieAlgebra.lowerCentralSeries_two_eq_bot_iff`,
  `LieAlgebra.nijenhuisSet_eq_univ_of_twoStepNilpotent`,
  `LieAlgebra.nijenhuisSet_eq_univ_of_lowerCentralSeries_two`,
  `LieAlgebra.nijenhuisSet_heisenberg_eq_univ`.
- `LieAlgebra.affineLineEnd`, `LieAlgebra.isCrossedHom_ad_affineLineEnd_iff`,
  `LieAlgebra.affineLineCrossedHomCaseI`, `LieAlgebra.isNijenhuisElem_affineLineCaseI_iff`,
  `LieAlgebra.affineLineCrossedHomCaseII`, `LieAlgebra.isNijenhuisElem_affineLineCaseII_iff`.
- `LieAlgebra.eq_zero_of_lie_ad_eq_zero_of_isKilling`,
  `LieAlgebra.nijenhuisSet_eq_singleton_zero_of_isKilling`,
  `LieAlgebra.nijenhuisSet_eq_singleton_zero_of_isSemisimple`,
  `LieAlgebra.nijenhuisSet_sl2_rat_eq_singleton_zero`,
  `LieAlgebra.exists_not_isNijenhuisElem_sl2_rat`.

## Source correspondence

In `main.tex` (`arXiv:1908.02549v3`, Section 5.3, ll. 1892–1954):
- Ex. 5.16 (ll. 1892–1896): `nijenhuisSet_eq_univ_of_twoStepNilpotent`,
  `nijenhuisSet_eq_univ_of_lowerCentralSeries_two`, `nijenhuisSet_heisenberg_eq_univ`.
- Ex. 5.17 (`\label{ex:2dim}`, ll. 1898–1938): `affineLineEnd`,
  `isCrossedHom_ad_affineLineEnd_iff`, `affineLineCrossedHomCaseI`,
  `isNijenhuisElem_affineLineCaseI_iff`, `affineLineCrossedHomCaseII`,
  `isNijenhuisElem_affineLineCaseII_iff`.
- Ex. 5.18 (ll. 1940–1954): `eq_zero_of_lie_ad_eq_zero_of_isKilling`,
  `nijenhuisSet_eq_singleton_zero_of_isKilling`, `nijenhuisSet_eq_singleton_zero_of_isSemisimple`.
-/

@[expose] public section

namespace Papers.arxiv_1908_02549

open _root_.LieAlgebra TauCeti.LieModule.Cohomology

namespace LieAlgebra

/-! ### 1. 2-step nilpotent Lie algebras and the Heisenberg Lie algebra -/

section TwoStepNilpotent

variable {R g : Type*} [CommRing R] [LieRing g] [LieAlgebra R g]

/-- Equivalence between the pointwise 2-step nilpotency condition `∀ x y z : g, ⁅x, ⁅y, z⁆⁆ = 0`
and vanishing of the lower central series `LieModule.lowerCentralSeries R g g 2 = ⊥`. -/
theorem lowerCentralSeries_two_eq_bot_iff :
    LieModule.lowerCentralSeries R g g 2 = ⊥ ↔ ∀ x y z : g, ⁅x, ⁅y, z⁆⁆ = 0 := by
  rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lie_eq_bot_iff]
  constructor
  · intro h x y z
    exact h x (LieSubmodule.mem_top x) ⁅y, z⁆
      (by rw [LieModule.lowerCentralSeries_succ]; exact LieSubmodule.lie_mem_lie trivial trivial)
  · intro h x _ u hu
    rw [LieModule.lowerCentralSeries_succ, ← LieSubmodule.mem_toSubmodule,
      LieSubmodule.lieIdeal_oper_eq_linear_span'] at hu
    refine Submodule.span_induction (fun v hv ↦ ?_) (by simp)
      (fun a b _ _ ha hb ↦ by rw [lie_add, ha, hb, add_zero])
      (fun r a _ ha ↦ by rw [lie_smul, ha, smul_zero]) hu
    obtain ⟨y, -, z, -, rfl⟩ := hv
    exact h x y z

/-- For any 2-step nilpotent Lie `R`-algebra `g` (`∀ x y z : g, ⁅x, ⁅y, z⁆⁆ = 0`) and any crossed
homomorphism `H` with respect to the adjoint action, every element of `g` is Nijenhuis:
`nijenhuisSet H = Set.univ`. -/
theorem nijenhuisSet_eq_univ_of_twoStepNilpotent (h2 : ∀ x y z : g, ⁅x, ⁅y, z⁆⁆ = 0)
    (H : CrossedHom (LieDerivation.ad R g)) :
    nijenhuisSet H = Set.univ := by
  ext x
  simp only [mem_nijenhuisSet_iff, Set.mem_univ, iff_true, isNijenhuisElem_def,
    LieDerivation.ad_apply_apply]
  refine ⟨fun y z ↦ h2 ⁅x, y⁆ x z, fun u v ↦ h2 ⁅x, u⁆ x v, fun y u ↦ h2 ⁅x, y⁆ x u, fun y ↦ ?_⟩
  rw [lie_add, h2 x y (H x), h2 x (H y) (H x), add_zero]

/-- If `LieModule.lowerCentralSeries R g g 2 = ⊥`, then `nijenhuisSet H = Set.univ` for every
`H : CrossedHom (LieDerivation.ad R g)`. -/
theorem nijenhuisSet_eq_univ_of_lowerCentralSeries_two
    (h2 : LieModule.lowerCentralSeries R g g 2 = ⊥)
    (H : CrossedHom (LieDerivation.ad R g)) :
    nijenhuisSet H = Set.univ :=
  nijenhuisSet_eq_univ_of_twoStepNilpotent (lowerCentralSeries_two_eq_bot_iff.mp h2) H

/-- On `TauCeti.heisenberg R`, every element is a Nijenhuis element for every crossed homomorphism
with respect to the adjoint action. -/
theorem nijenhuisSet_heisenberg_eq_univ
    (H : CrossedHom (LieDerivation.ad R (TauCeti.heisenberg R))) :
    nijenhuisSet H = Set.univ :=
  nijenhuisSet_eq_univ_of_lowerCentralSeries_two (TauCeti.lowerCentralSeries_heisenberg_two R) H

end TwoStepNilpotent

/-! ### 2. 2D non-abelian Lie algebra `TauCeti.LieAlgebra.AffineLine R` -/

section AffineLineExample

open TauCeti.LieAlgebra

section BasisDefs

variable (R : Type*) [CommRing R]

/-- Basis element `e₁ = (0, 1) = AffineLine.translation R` of `AffineLine R` in the convention
`⁅e₁, e₂⁆ = e₁`. -/
def affineLineE₁ : AffineLine R := AffineLine.translation R

/-- Definitional formula for `affineLineE₁`. -/
theorem affineLineE₁_def : affineLineE₁ R = AffineLine.translation R := rfl

/-- Basis element `e₂ = (-1, 0) = -AffineLine.dilation R` of `AffineLine R` satisfying
`⁅e₁, e₂⁆ = e₁`. -/
def affineLineE₂ : AffineLine R := -AffineLine.dilation R

/-- Definitional formula for `affineLineE₂`. -/
theorem affineLineE₂_def : affineLineE₂ R = -AffineLine.dilation R := rfl

end BasisDefs

variable {R : Type*} [CommRing R]

@[simp, grind =] theorem fst_affineLineE₁ : (affineLineE₁ R).1 = 0 := by simp [affineLineE₁_def]
@[simp, grind =] theorem snd_affineLineE₁ : (affineLineE₁ R).2 = 1 := by simp [affineLineE₁_def]
@[simp, grind =] theorem fst_affineLineE₂ : (affineLineE₂ R).1 = -1 := by simp [affineLineE₂_def]
@[simp, grind =] theorem snd_affineLineE₂ : (affineLineE₂ R).2 = 0 := by simp [affineLineE₂_def]

/-- Defining bracket `[e₁, e₂] = e₁` on `AffineLine R`. -/
@[simp] theorem lie_affineLineE₁_affineLineE₂ :
    ⁅affineLineE₁ R, affineLineE₂ R⁆ = affineLineE₁ R := by ext <;> simp

/-- Coordinate expansion `u = u.2 • e₁ + (-u.1) • e₂` of any `u : AffineLine R`. -/
theorem eq_smul_affineLineE₁_add_smul_affineLineE₂ (u : AffineLine R) :
    u = u.2 • affineLineE₁ R + (-u.1) • affineLineE₂ R := by ext <;> simp

/-- Linear endomorphism of `AffineLine R` represented in the basis `{e₁, e₂}` by the matrix
`[[a₁₁, a₁₂], [a₂₁, a₂₂]]`, sending `e₁ ↦ a₁₁ • e₁ + a₂₁ • e₂` and `e₂ ↦ a₁₂ • e₁ + a₂₂ • e₂`. -/
def affineLineEnd (a₁₁ a₁₂ a₂₁ a₂₂ : R) : AffineLine R →ₗ[R] AffineLine R where
  toFun u := (u.2 * a₁₁ - u.1 * a₁₂) • affineLineE₁ R + (u.2 * a₂₁ - u.1 * a₂₂) • affineLineE₂ R
  map_add' _ _ := by ext <;> simp <;> ring
  map_smul' _ _ := by ext <;> simp <;> ring

/-- Definitional formula for `affineLineEnd`. -/
theorem affineLineEnd_def (a₁₁ a₁₂ a₂₁ a₂₂ : R) (u : AffineLine R) :
    affineLineEnd a₁₁ a₁₂ a₂₁ a₂₂ u =
      (u.2 * a₁₁ - u.1 * a₁₂) • affineLineE₁ R + (u.2 * a₂₁ - u.1 * a₂₂) • affineLineE₂ R := rfl

@[simp, grind =] theorem affineLineEnd_apply_e₁ (a₁₁ a₁₂ a₂₁ a₂₂ : R) :
    affineLineEnd a₁₁ a₁₂ a₂₁ a₂₂ (affineLineE₁ R) =
      a₁₁ • affineLineE₁ R + a₂₁ • affineLineE₂ R := by ext <;> simp [affineLineEnd_def]

@[simp, grind =] theorem affineLineEnd_apply_e₂ (a₁₁ a₁₂ a₂₁ a₂₂ : R) :
    affineLineEnd a₁₁ a₁₂ a₂₁ a₂₂ (affineLineE₂ R) =
      a₁₂ • affineLineE₁ R + a₂₂ • affineLineE₂ R := by ext <;> simp [affineLineEnd_def]

@[simp, grind =] theorem fst_affineLineEnd (a₁₁ a₁₂ a₂₁ a₂₂ : R) (u : AffineLine R) :
    (affineLineEnd a₁₁ a₁₂ a₂₁ a₂₂ u).1 = u.1 * a₂₂ - u.2 * a₂₁ := by simp [affineLineEnd_def]

@[simp, grind =] theorem snd_affineLineEnd (a₁₁ a₁₂ a₂₁ a₂₂ : R) (u : AffineLine R) :
    (affineLineEnd a₁₁ a₁₂ a₂₁ a₂₂ u).2 = u.2 * a₁₁ - u.1 * a₁₂ := by simp [affineLineEnd_def]

/-- Over any commutative ring `R`, `affineLineEnd a₁₁ a₁₂ a₂₁ a₂₂` is a crossed homomorphism for
the adjoint action on `AffineLine R` if and only if `a₂₁ = 0 ∧ (1 + a₁₁) * a₂₂ = 0`. -/
theorem isCrossedHom_ad_affineLineEnd_iff (a₁₁ a₁₂ a₂₁ a₂₂ : R) :
    IsCrossedHom (LieDerivation.ad R (AffineLine R)) (affineLineEnd a₁₁ a₁₂ a₂₁ a₂₂) ↔
      a₂₁ = 0 ∧ (1 + a₁₁) * a₂₂ = 0 := by
  rw [isCrossedHom_ad_iff]
  constructor
  · intro h
    have he := h (affineLineE₁ R) (affineLineE₂ R)
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    simp only [lie_affineLineE₁_affineLineE₂, affineLineEnd_apply_e₁, affineLineEnd_apply_e₂,
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, fst_affineLineE₁, snd_affineLineE₁,
      fst_affineLineE₂, snd_affineLineE₂, AffineLine.fst_lie, AffineLine.snd_lie,
      smul_eq_mul] at h1 h2
    have ha₂₁ : a₂₁ = 0 := by linear_combination -h1
    refine ⟨ha₂₁, ?_⟩
    rw [ha₂₁] at h2
    linear_combination -h2
  · rintro ⟨rfl, hprod⟩ x y
    ext
    · simp
    · simp only [AffineLine.snd_lie, snd_affineLineEnd, fst_affineLineEnd, Prod.snd_add,
        AffineLine.fst_lie, mul_zero, sub_zero]
      linear_combination (y.1 * x.2 - x.1 * y.2) * hprod

/-- Bundled crossed homomorphism on `AffineLine R` with matrix `[[a₁₁, a₁₂], [0, 0]]` in the basis
`{e₁, e₂}`. -/
def affineLineCrossedHomCaseI (a₁₁ a₁₂ : R) : CrossedHom (LieDerivation.ad R (AffineLine R)) :=
  ((isCrossedHom_ad_affineLineEnd_iff a₁₁ a₁₂ 0 0).mpr ⟨rfl, mul_zero _⟩).toCrossedHom

/-- Definitional formula for `affineLineCrossedHomCaseI`. -/
theorem affineLineCrossedHomCaseI_def (a₁₁ a₁₂ : R) :
    (affineLineCrossedHomCaseI a₁₁ a₁₂).toLinearMap = affineLineEnd a₁₁ a₁₂ 0 0 := rfl

@[simp, grind =] theorem affineLineCrossedHomCaseI_apply (a₁₁ a₁₂ : R) (u : AffineLine R) :
    affineLineCrossedHomCaseI a₁₁ a₁₂ u = affineLineEnd a₁₁ a₁₂ 0 0 u := rfl

private lemma isNijenhuisElem_affineLine_iff_fourth
    (H : CrossedHom (LieDerivation.ad R (AffineLine R))) (x : AffineLine R) :
    IsNijenhuisElem H x ↔ ∀ y : AffineLine R, ⁅x, ⁅y, H x⁆ + ⁅H y, H x⁆⁆ = 0 := by
  rw [isNijenhuisElem_def]
  have h1 : ∀ y z : AffineLine R, ⁅⁅x, y⁆, ⁅x, z⁆⁆ = 0 := fun y z ↦
    AffineLine.ext (AffineLine.fst_lie _ _) (by
      rw [AffineLine.snd_lie, AffineLine.fst_lie, AffineLine.fst_lie, zero_mul, mul_zero, sub_zero,
        Prod.snd_zero])
  simp only [LieDerivation.ad_apply_apply, h1, forall_const, true_and]

/-- Over any commutative ring `R`, `t₁ • e₁ + t₂ • e₂` is a Nijenhuis element for
`affineLineCrossedHomCaseI a₁₁ a₁₂` if and only if `t₂ * (t₁ * a₁₁ + t₂ * a₁₂) = 0`. -/
theorem isNijenhuisElem_affineLineCaseI_iff (a₁₁ a₁₂ t₁ t₂ : R) :
    IsNijenhuisElem (affineLineCrossedHomCaseI a₁₁ a₁₂)
        (t₁ • affineLineE₁ R + t₂ • affineLineE₂ R) ↔
      t₂ * (t₁ * a₁₁ + t₂ * a₁₂) = 0 := by
  rw [isNijenhuisElem_affineLine_iff_fourth]
  refine ⟨fun h ↦ ?_, fun h y ↦ AffineLine.ext (by simp) ?_⟩
  · have he₂ := congrArg Prod.snd (h (affineLineE₂ R))
    simp only [affineLineCrossedHomCaseI_apply, AffineLine.snd_lie, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, fst_affineLineE₁, snd_affineLineE₁, fst_affineLineE₂,
      snd_affineLineE₂, fst_affineLineEnd, snd_affineLineEnd, AffineLine.fst_lie, smul_eq_mul,
      Prod.snd_zero] at he₂
    linear_combination he₂
  · simp only [affineLineCrossedHomCaseI_apply, AffineLine.snd_lie, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, fst_affineLineE₁, snd_affineLineE₁, fst_affineLineE₂,
      snd_affineLineE₂, fst_affineLineEnd, snd_affineLineEnd, AffineLine.fst_lie, smul_eq_mul,
      Prod.snd_zero]
    linear_combination -y.1 * h

/-- In Case (i), every scalar multiple `t₁ • e₁` is a Nijenhuis element. -/
theorem isNijenhuisElem_affineLineCaseI_smul_e₁ (a₁₁ a₁₂ t₁ : R) :
    IsNijenhuisElem (affineLineCrossedHomCaseI a₁₁ a₁₂) (t₁ • affineLineE₁ R) := by
  simpa using (isNijenhuisElem_affineLineCaseI_iff a₁₁ a₁₂ t₁ 0).mpr (by ring)

/-- Bundled crossed homomorphism on `AffineLine R` with matrix `[[-1, a₁₂], [0, a₂₂]]` in the basis
`{e₁, e₂}`. -/
def affineLineCrossedHomCaseII (a₁₂ a₂₂ : R) : CrossedHom (LieDerivation.ad R (AffineLine R)) :=
  ((isCrossedHom_ad_affineLineEnd_iff (-1) a₁₂ 0 a₂₂).mpr
    ⟨rfl, by rw [add_neg_cancel, zero_mul]⟩).toCrossedHom

/-- Definitional formula for `affineLineCrossedHomCaseII`. -/
theorem affineLineCrossedHomCaseII_def (a₁₂ a₂₂ : R) :
    (affineLineCrossedHomCaseII a₁₂ a₂₂).toLinearMap = affineLineEnd (-1) a₁₂ 0 a₂₂ := rfl

@[simp, grind =] theorem affineLineCrossedHomCaseII_apply (a₁₂ a₂₂ : R) (u : AffineLine R) :
    affineLineCrossedHomCaseII a₁₂ a₂₂ u = affineLineEnd (-1) a₁₂ 0 a₂₂ u := rfl

/-- Over any commutative ring `R`, `t₁ • e₁ + t₂ • e₂` is a Nijenhuis element for
`affineLineCrossedHomCaseII a₁₂ a₂₂` if and only if `t₂ * (t₂ * a₁₂ - t₁ * a₂₂ - t₁) = 0`. -/
theorem isNijenhuisElem_affineLineCaseII_iff (a₁₂ a₂₂ t₁ t₂ : R) :
    IsNijenhuisElem (affineLineCrossedHomCaseII a₁₂ a₂₂)
        (t₁ • affineLineE₁ R + t₂ • affineLineE₂ R) ↔
      t₂ * (t₂ * a₁₂ - t₁ * a₂₂ - t₁) = 0 := by
  rw [isNijenhuisElem_affineLine_iff_fourth]
  refine ⟨fun h ↦ ?_, fun h y ↦ AffineLine.ext (by simp) ?_⟩
  · have he₂ := congrArg Prod.snd (h (affineLineE₂ R))
    simp only [affineLineCrossedHomCaseII_apply, AffineLine.snd_lie, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, fst_affineLineE₁, snd_affineLineE₁, fst_affineLineE₂,
      snd_affineLineE₂, fst_affineLineEnd, snd_affineLineEnd, AffineLine.fst_lie, smul_eq_mul,
      Prod.snd_zero] at he₂
    linear_combination he₂
  · simp only [affineLineCrossedHomCaseII_apply, AffineLine.snd_lie, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, fst_affineLineE₁, snd_affineLineE₁, fst_affineLineE₂,
      snd_affineLineE₂, fst_affineLineEnd, snd_affineLineEnd, AffineLine.fst_lie, smul_eq_mul,
      Prod.snd_zero]
    linear_combination -y.1 * h

/-- Positive witness for Case (ii): `e₁ + e₂` is a Nijenhuis element for `[[-1, 2], [0, 1]]`
(and nonzero whenever `[Nontrivial R]`). -/
theorem isNijenhuisElem_affineLineCaseII_e₁_add_e₂ :
    IsNijenhuisElem (affineLineCrossedHomCaseII (2 : R) 1) (affineLineE₁ R + affineLineE₂ R) := by
  simpa using (isNijenhuisElem_affineLineCaseII_iff (2 : R) 1 1 1).mpr (by ring)

/-- Over any `[Nontrivial R]`, the Nijenhuis witness `e₁ + e₂` in `AffineLine R` is nonzero. -/
theorem affineLineE₁_add_affineLineE₂_ne_zero [Nontrivial R] :
    affineLineE₁ R + affineLineE₂ R ≠ 0 := fun h ↦ by
  have h2 := congrArg Prod.snd h; simp at h2

/-- Negative witness in Case (i): over any `[Nontrivial R]`, `e₂` is **not** a Nijenhuis element
for `affineLineCrossedHomCaseI 0 1`. -/
theorem not_isNijenhuisElem_affineLineCaseI_e₂ [Nontrivial R] :
    ¬ IsNijenhuisElem (affineLineCrossedHomCaseI (0 : R) 1) (affineLineE₂ R) := by
  have hiff := isNijenhuisElem_affineLineCaseI_iff (0 : R) 1 0 1
  simp only [zero_smul, one_smul, zero_add, mul_zero, mul_one] at hiff
  exact hiff.not.mpr one_ne_zero

/-- Negative witness in Case (ii): whenever `(2 : R) ≠ 0`, `e₂` is **not** a Nijenhuis element for
`affineLineCrossedHomCaseII 2 1`. -/
theorem not_isNijenhuisElem_affineLineCaseII_e₂ (h2 : (2 : R) ≠ 0) :
    ¬ IsNijenhuisElem (affineLineCrossedHomCaseII (2 : R) 1) (affineLineE₂ R) := by
  have hiff := isNijenhuisElem_affineLineCaseII_iff (2 : R) 1 0 1
  simp only [zero_smul, one_smul, zero_add, zero_mul, sub_zero, one_mul] at hiff
  rwa [hiff]

/-- Negative witness for `IsLinearDeformation`: over any `[CommRing R] [Nontrivial R]`,
`affineLineEnd 0 0 1 0` is **not** a linear deformation of `0` on `AffineLine R` for `ad`. -/
theorem not_isLinearDeformation_zero_affineLineEnd [Nontrivial R] :
    ¬ IsLinearDeformation (0 : CrossedHom (LieDerivation.ad R (AffineLine R)))
      (affineLineEnd (0 : R) 0 1 0) := fun h ↦
  one_ne_zero ((isCrossedHom_ad_affineLineEnd_iff (0 : R) 0 1 0).mp (by simpa using h 1)).1

/-- Positive witness for non-trivial `IsLinearDeformation`: on `TauCeti.heisenberg R`, the linear
map `heisenbergCoordMap R 0 1 (TauCeti.heisenbergY R)` generates a linear deformation of
`heisenbergWeightOneCrossedHom R` over any commutative ring `R`. -/
theorem isLinearDeformation_heisenbergCoordMap :
    IsLinearDeformation (heisenbergWeightOneCrossedHom R)
      (heisenbergCoordMap R 0 1 (TauCeti.heisenbergY R)) := by
  refine isLinearDeformation_of_cocycle_and_abelian
    (heisenbergCocycleWitness_mem_crossedCocycles R) fun A B ↦ ?_
  rw [heisenbergCoordMap_apply, heisenbergCoordMap_apply, smul_lie, lie_smul, lie_self,
    smul_zero, smul_zero]

/-- Negative witness for `IsTrivialLinearDeformation` (and `IsEquivalentLinearDeformation` to `0`):
over any `[CommRing R] [Invertible (2 : R)] [Nontrivial R]`,
`heisenbergCoordMap R 0 1 (TauCeti.heisenbergY R)` is a linear deformation of
`heisenbergWeightOneCrossedHom R` that is **not** trivial. -/
theorem not_isTrivialLinearDeformation_heisenbergCoordMap [Invertible (2 : R)] [Nontrivial R] :
    ¬ IsTrivialLinearDeformation (heisenbergWeightOneCrossedHom R)
      (heisenbergCoordMap R 0 1 (TauCeti.heisenbergY R)) := by
  intro htriv
  have hcl := htriv.cohomologyClass_eq
  have h0 : crossedCohomologyMk (heisenbergWeightOneCrossedHom R) 1
      ⟨(oneCochainEquiv R _ _).symm 0, (isLinearDeformation_zero _).mem_crossedCocycles⟩ = 0 := by
    rw [crossedCohomologyMk_eq_zero_iff, mem_crossedCoboundaries_succ_iff]
    exact ⟨0, by simp⟩
  rw [h0, eq_comm, crossedCohomologyMk_eq_zero_iff] at hcl
  exact heisenbergCocycleWitness_not_mem_crossedCoboundaries R hcl

end AffineLineExample

/-! ### 3. Semisimple / Killing rigidity in characteristic zero -/

section KillingRigidity

variable {K g h : Type*} [Field K] [CharZero K] [LieRing g] [LieAlgebra K g]
variable [LieRing h] [LieAlgebra K h]

/-- Over a field `K` of characteristic zero, if `g` has nondegenerate Killing form
(`[_root_.LieAlgebra.IsKilling K g]`) and `⁅x, g⁆` is abelian
(`∀ y z : g, ⁅⁅x, y⁆, ⁅x, z⁆⁆ = 0`), then `x = 0`. -/
theorem eq_zero_of_lie_ad_eq_zero_of_isKilling [_root_.LieAlgebra.IsKilling K g] {x : g}
    (hx : ∀ y z : g, ⁅⁅x, y⁆, ⁅x, z⁆⁆ = 0) : x = 0 := by
  have hnd := _root_.LieAlgebra.IsKilling.killingForm_nondegenerate K g
  -- Step 1: `⁅x, ⁅⁅x, z⁆, w⁆⁆ = 0` for all `z, w` by invariance & nondegeneracy of `killingForm`.
  have hstep1 : ∀ z w : g, ⁅x, ⁅⁅x, z⁆, w⁆⁆ = 0 := fun z w ↦
    hnd.1 _ fun y ↦ by
      rw [LieModule.traceForm_comm K g g _ y, ← LieModule.traceForm_apply_lie_apply K g g y x,
        ← LieModule.traceForm_apply_lie_apply K g g ⁅y, x⁆ ⁅x, z⁆ w,
        ← lie_skew y x, neg_lie, hx y z, neg_zero, map_zero, LinearMap.zero_apply]
  -- Step 2: `⁅⁅x, ⁅x, z⁆⁆, w⁆ = 0` for all `w` by Jacobi + `hx`, so `⁅x, ⁅x, z⁆⁆ = 0` by
  -- invariance and nondegeneracy of `killingForm`.
  have hstep2 : ∀ z : g, ⁅x, ⁅x, z⁆⁆ = 0 := fun z ↦ by
    have hcomm : ∀ w : g, ⁅⁅x, ⁅x, z⁆⁆, w⁆ = 0 := fun w ↦ by
      have hjac := leibniz_lie x ⁅x, z⁆ w
      rw [hstep1 z w, hx z w, add_zero] at hjac
      exact hjac.symm
    have had : ad K g ⁅x, ⁅x, z⁆⁆ = 0 := LinearMap.ext hcomm
    exact hnd.1 _ fun w ↦ by
      rw [killingForm_apply_apply, had, LinearMap.zero_comp, map_zero]
  -- Step 3: `(ad K g x) ^ 2 = 0`, so `ad K g x` is nilpotent.
  have hnil : IsNilpotent (ad K g x) := ⟨2, by ext z; simp [sq, hstep2 z]⟩
  -- Step 4: If `x ≠ 0`, Jacobson–Morozov yields `(h₀, x, f₀)` with `⁅⁅x, h₀⁆, ⁅x, f₀⁆⁆ = 4 • x`.
  by_contra hx0
  obtain ⟨h₀, f₀, ht⟩ := TauCeti.exists_isSl2Triple_of_isNilpotent_ad hnil hx0
  have hcalc : ⁅⁅x, h₀⁆, ⁅x, f₀⁆⁆ = (4 : ℕ) • x := by
    have hxh : ⁅x, h₀⁆ = -(2 • x) := by rw [← lie_skew x h₀, ht.lie_h_e_nsmul]
    rw [hxh, ht.lie_e_f, neg_lie, two_smul, add_lie, hxh, two_smul]; abel
  have hzero : (4 : ℕ) • x = 0 := hcalc.symm.trans (hx h₀ f₀)
  rw [← Nat.cast_smul_eq_nsmul K 4 x] at hzero
  exact hx0 ((smul_eq_zero.mp hzero).resolve_left (Nat.cast_ne_zero.mpr (by decide)))

/-- Over any characteristic-zero field `K`, for any Lie algebra `g` with
`[_root_.LieAlgebra.IsKilling K g]`, any target Lie algebra `h`, any action `ρ`, and any crossed
homomorphism `H : CrossedHom ρ`, `nijenhuisSet H = {0}`. -/
theorem nijenhuisSet_eq_singleton_zero_of_isKilling [_root_.LieAlgebra.IsKilling K g]
    {ρ : g →ₗ⁅K⁆ LieDerivation K h h} (H : CrossedHom ρ) : nijenhuisSet H = {0} :=
  Set.ext fun _ ↦ ⟨fun hx ↦ eq_zero_of_lie_ad_eq_zero_of_isKilling (K := K) hx.1,
    fun hx ↦ hx ▸ isNijenhuisElem_zero H⟩

/-- Over any characteristic-zero field `K`, for any finite-dimensional semisimple Lie algebra `g`
and any crossed homomorphism `H : CrossedHom ρ`, `nijenhuisSet H = {0}`. -/
theorem nijenhuisSet_eq_singleton_zero_of_isSemisimple [FiniteDimensional K g]
    [_root_.LieAlgebra.IsSemisimple K g]
    {ρ : g →ₗ⁅K⁆ LieDerivation K h h} (H : CrossedHom ρ) : nijenhuisSet H = {0} :=
  nijenhuisSet_eq_singleton_zero_of_isKilling H

/-- Concrete witness on `sl (Fin 2) ℚ`: `nijenhuisSet` of any crossed homomorphism out of
`sl (Fin 2) ℚ` is `{0}`. -/
theorem nijenhuisSet_sl2_rat_eq_singleton_zero
    {ρ : _root_.LieAlgebra.SpecialLinear.sl (Fin 2) ℚ →ₗ⁅ℚ⁆
      LieDerivation ℚ (_root_.LieAlgebra.SpecialLinear.sl (Fin 2) ℚ)
        (_root_.LieAlgebra.SpecialLinear.sl (Fin 2) ℚ)}
    (H : CrossedHom ρ) : nijenhuisSet H = {0} :=
  nijenhuisSet_eq_singleton_zero_of_isKilling H

/-- Concrete negative witness on `sl (Fin 2) ℚ`: there exists a non-Nijenhuis element for `0` on
`sl (Fin 2) ℚ` (namely `E₀₁`). -/
theorem exists_not_isNijenhuisElem_sl2_rat :
    ∃ x : _root_.LieAlgebra.SpecialLinear.sl (Fin 2) ℚ,
      ¬ IsNijenhuisElem
        (0 : CrossedHom
          (LieDerivation.ad ℚ (_root_.LieAlgebra.SpecialLinear.sl (Fin 2) ℚ))) x :=
  ⟨TauCeti.slFinTwoBasis ℚ 0, fun hx ↦ (TauCeti.slFinTwoBasis ℚ).ne_zero 0 <| by
    have hmem : TauCeti.slFinTwoBasis ℚ 0 ∈
        nijenhuisSet (0 : CrossedHom
          (LieDerivation.ad ℚ (_root_.LieAlgebra.SpecialLinear.sl (Fin 2) ℚ))) := hx
    rwa [nijenhuisSet_sl2_rat_eq_singleton_zero, Set.mem_singleton_iff] at hmem⟩

end KillingRigidity

end LieAlgebra

end Papers.arxiv_1908_02549

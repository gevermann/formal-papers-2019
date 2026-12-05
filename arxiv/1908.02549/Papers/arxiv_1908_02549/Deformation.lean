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

public import Papers.arxiv_1908_02549.Cohomology

/-!
# Linear Deformations and Nijenhuis Elements of Crossed Homomorphisms

Formalization of Section 5.3 (Part 1) of Y. Pei, Y. Sheng, R. Tang, and K. Zhao, *Actions of
monoidal categories and representations of Cartan type Lie algebras* (`arXiv:1908.02549v3`,
ll. 1759–1884), proved under standard Lean axioms over an arbitrary commutative ring `R`
(requiring `[Invertible (2 : R)]` only to separate linear and quadratic coefficients in the
deformation parameter `t`):

1. **Linear deformations**: `IsLinearDeformation`, algebraic sufficiency over any `[CommRing R]`
   (`isLinearDeformation_of_cocycle_and_abelian`), and cocycle + abelian-bracket characterization
   under `[Invertible (2 : R)]` (`isLinearDeformation_iff`,
   `isLinearDeformation_iff_mem_crossedCocycles`).
2. **Equivalent and trivial linear deformations**: `idAddAd`, `idAddAct`,
   `IsEquivalentLinearDeformation`, `IsTrivialLinearDeformation`,
   `isEquivalentLinearDeformation_iff`, and `H^1(g, h)` invariance
   (`IsEquivalentLinearDeformation.cohomologyClass_eq`).
3. **Nijenhuis elements and trivial deformations**: `IsNijenhuisElem`, `nijenhuisSet`,
   `CrossedHom.conjPullback`, the purely algebraic proof over any `[CommRing R]` that
   `d_{ρ_H}(-H x)` generates a trivial linear deformation
   (`IsNijenhuisElem.isLinearDeformation_crossedDiffLinearZero_neg`,
   `IsNijenhuisElem.isTrivialLinearDeformation_crossedDiffLinearZero_neg`), and the converse
   `isTrivialLinearDeformation_iff` under `[Invertible (2 : R)]`.

## Main declarations

- `LieAlgebra.IsLinearDeformation`, `LieAlgebra.isLinearDeformation_of_cocycle_and_abelian`,
  `LieAlgebra.isLinearDeformation_iff`, `LieAlgebra.isLinearDeformation_iff_mem_crossedCocycles`,
  `LieAlgebra.IsLinearDeformation.mem_crossedCocycles`.
- `LieAlgebra.idAddAd`, `LieAlgebra.idAddAct`, `LieAlgebra.IsEquivalentLinearDeformation`,
  `LieAlgebra.IsTrivialLinearDeformation`, `LieAlgebra.isEquivalentLinearDeformation_iff`,
  `LieAlgebra.IsEquivalentLinearDeformation.cohomologyClass_eq`.
- `LieAlgebra.IsNijenhuisElem`, `LieAlgebra.nijenhuisSet`, `LieAlgebra.CrossedHom.conjPullback`,
  `LieAlgebra.IsNijenhuisElem.isLinearDeformation_crossedDiffLinearZero_neg`,
  `LieAlgebra.IsNijenhuisElem.isTrivialLinearDeformation_crossedDiffLinearZero_neg`,
  `LieAlgebra.isTrivialLinearDeformation_iff`.

## Source correspondence

In `main.tex` (`arXiv:1908.02549v3`, Section 5.3, ll. 1759–1884):
- Def. 5.10, Eqs. (23)–(24) (`\label{deformation-1}`, `\label{deformation-2}`, ll. 1763–1772):
  `IsLinearDeformation`, `isLinearDeformation_of_cocycle_and_abelian`, `isLinearDeformation_iff`,
  `isLinearDeformation_iff_mem_crossedCocycles`.
- Def. 5.11, Eqs. (25)–(29) (`\label{eq:Nij1}`–`\label{eq:Nij3}`, ll. 1774–1819):
  `idAddAd`, `idAddAct`, `IsEquivalentLinearDeformation`, `IsTrivialLinearDeformation`,
  `isEquivalentLinearDeformation_iff`.
- Thm. 5.12 (`\label{thm:iso3}`, ll. 1823–1826):
  `IsEquivalentLinearDeformation.cohomologyClass_eq`.
- Def. 5.13, Eq. (30) (`\label{eq:Nij4}`, ll. 1828–1835): `IsNijenhuisElem`, `nijenhuisSet`.
- Lem. 5.15 (`\label{lem:isomorphism}`, ll. 1851–1858): `CrossedHom.conjPullback` (via
  `IsCrossedHom.pullback_equiv`).
- Thm. 5.14 (`\label{thm:trivial}`, ll. 1845–1884):
  `IsNijenhuisElem.isLinearDeformation_crossedDiffLinearZero_neg`,
  `IsNijenhuisElem.isTrivialLinearDeformation_crossedDiffLinearZero_neg`,
  `isTrivialLinearDeformation_iff`.
-/

@[expose] public section

namespace Papers.arxiv_1908_02549

open _root_.LieAlgebra TauCeti.LieModule.Cohomology

namespace LieAlgebra

/-! ### 1. Linear deformations of crossed homomorphisms -/

section LinearDeformation

variable {R g h : Type*} [CommRing R] [LieRing g] [LieAlgebra R g] [LieRing h] [LieAlgebra R h]
variable {ρ : g →ₗ⁅R⁆ LieDerivation R h h}

/-- A linear map `ℌ : g →ₗ[R] h` generates a *(one-parameter) linear deformation* of a crossed
homomorphism `H : CrossedHom ρ` if `H + t • ℌ` is a crossed homomorphism with respect to `ρ` for
all scalars `t : R`. -/
def IsLinearDeformation (H : CrossedHom ρ) (ℌ : g →ₗ[R] h) : Prop :=
  ∀ t : R, IsCrossedHom ρ (H.toLinearMap + t • ℌ)

/-- Definitional formula for `IsLinearDeformation`. -/
theorem isLinearDeformation_def (H : CrossedHom ρ) (ℌ : g →ₗ[R] h) :
    IsLinearDeformation H ℌ ↔ ∀ t : R, IsCrossedHom ρ (H.toLinearMap + t • ℌ) := Iff.rfl

/-- The zero linear map always generates a linear deformation. -/
@[simp, grind .] theorem isLinearDeformation_zero (H : CrossedHom ρ) :
    IsLinearDeformation H 0 := fun _ ↦ by simp

/-- Extract the crossed homomorphism property of `H + t • ℌ` at a scalar `t : R`. -/
theorem IsLinearDeformation.isCrossedHom {H : CrossedHom ρ} {ℌ : g →ₗ[R] h}
    (hℌ : IsLinearDeformation H ℌ) (t : R) : IsCrossedHom ρ (H.toLinearMap + t • ℌ) := hℌ t

private lemma extract_linear_quad {M : Type*} [AddCommGroup M] [Module R M] [Invertible (2 : R)]
    {a b : M} (h : ∀ t : R, t • a + (t * t) • b = 0) : a = 0 ∧ b = 0 := by
  have h1 : a + b = 0 := by simpa using h 1
  have hneg : -a + b = 0 := by simpa using h (-1)
  have h2b : (2 : R) • b = 0 := by
    rw [two_smul, show b + b = (a + b) + (-a + b) by abel, h1, hneg, add_zero]
  have hb : b = 0 := by
    simpa [smul_smul, invOf_mul_self] using congrArg (fun v : M ↦ ⅟(2 : R) • v) h2b
  exact ⟨by simpa [hb] using h1, hb⟩

private lemma linearDeformation_defect (H : CrossedHom ρ) (ℌ : g →ₗ[R] h) (t : R) (x y : g) :
    ρ x ((H.toLinearMap + t • ℌ) y) - ρ y ((H.toLinearMap + t • ℌ) x) +
        ⁅(H.toLinearMap + t • ℌ) x, (H.toLinearMap + t • ℌ) y⁆ -
        (H.toLinearMap + t • ℌ) ⁅x, y⁆ =
      t • (ρ x (ℌ y) - ρ y (ℌ x) + ⁅H x, ℌ y⁆ + ⁅ℌ x, H y⁆ - ℌ ⁅x, y⁆) +
        (t * t) • ⁅ℌ x, ℌ y⁆ := by
  simp only [LinearMap.add_apply, LinearMap.smul_apply, CrossedHom.coe_toLinearMap, map_add,
    map_smul, add_lie, lie_add, smul_lie, lie_smul, smul_add, smul_sub, smul_smul,
    H.map_lie_crossed x y]
  abel

private lemma cocycle_eq_iff_deformation_eq (H : CrossedHom ρ) (ℌ : g →ₗ[R] h) (x y : g) :
    ρ x (ℌ y) - ρ y (ℌ x) + ⁅H x, ℌ y⁆ + ⁅ℌ x, H y⁆ - ℌ ⁅x, y⁆ = 0 ↔
      ρ x (ℌ y) - ρ y (ℌ x) + ⁅H x, ℌ y⁆ - ⁅H y, ℌ x⁆ - ℌ ⁅x, y⁆ = 0 := by
  have heq : ρ x (ℌ y) - ρ y (ℌ x) + ⁅H x, ℌ y⁆ + ⁅ℌ x, H y⁆ - ℌ ⁅x, y⁆ =
      ρ x (ℌ y) - ρ y (ℌ x) + ⁅H x, ℌ y⁆ - ⁅H y, ℌ x⁆ - ℌ ⁅x, y⁆ := by
    rw [← lie_skew (ℌ x) (H y)]
    abel
  rw [heq]

/-- Over any commutative ring `R`, a `1`-cocycle `ℌ` of `H` whose values pairwise commute in `h`
generates a linear deformation of `H`. -/
theorem isLinearDeformation_of_cocycle_and_abelian {H : CrossedHom ρ} {ℌ : g →ₗ[R] h}
    (hcoc : (oneCochainEquiv R g h).symm ℌ ∈ crossedCocycles H 1)
    (hab : ∀ x y : g, ⁅ℌ x, ℌ y⁆ = 0) :
    IsLinearDeformation H ℌ := by
  rw [oneCochainEquiv_symm_mem_crossedCocycles_iff] at hcoc
  intro t x y
  apply eq_of_sub_eq_zero
  rw [← neg_eq_zero, neg_sub, linearDeformation_defect, hab x y, smul_zero, add_zero,
    (cocycle_eq_iff_deformation_eq H ℌ x y).mpr (hcoc x y), smul_zero]

/-- Characterization of linear deformations under `[Invertible (2 : R)]`: `ℌ` generates a linear
deformation of `H` if and only if it satisfies the `1`-cocycle equation and has pairwise commuting
values in `h`. -/
theorem isLinearDeformation_iff [Invertible (2 : R)] (H : CrossedHom ρ) (ℌ : g →ₗ[R] h) :
    IsLinearDeformation H ℌ ↔
      (∀ x y : g, ρ x (ℌ y) - ρ y (ℌ x) + ⁅H x, ℌ y⁆ + ⁅ℌ x, H y⁆ - ℌ ⁅x, y⁆ = 0) ∧
      (∀ x y : g, ⁅ℌ x, ℌ y⁆ = 0) := by
  refine ⟨fun hdef ↦ ?_, fun ⟨hcoc, hab⟩ ↦ isLinearDeformation_of_cocycle_and_abelian ?_ hab⟩
  · have hpair : ∀ x y : g,
        (ρ x (ℌ y) - ρ y (ℌ x) + ⁅H x, ℌ y⁆ + ⁅ℌ x, H y⁆ - ℌ ⁅x, y⁆ = 0) ∧
        ⁅ℌ x, ℌ y⁆ = 0 := fun x y ↦
      extract_linear_quad fun t ↦ by
        rw [← linearDeformation_defect H ℌ t x y, (hdef t).map_lie x y, sub_self]
    exact ⟨fun x y ↦ (hpair x y).1, fun x y ↦ (hpair x y).2⟩
  · rw [oneCochainEquiv_symm_mem_crossedCocycles_iff]
    exact fun x y ↦ (cocycle_eq_iff_deformation_eq H ℌ x y).mp (hcoc x y)

/-- Cohomological characterization of linear deformations under `[Invertible (2 : R)]`: `ℌ`
generates a linear deformation of `H` iff it is a `1`-cocycle of `H` with pairwise commuting
values in `h`. -/
theorem isLinearDeformation_iff_mem_crossedCocycles [Invertible (2 : R)] (H : CrossedHom ρ)
    (ℌ : g →ₗ[R] h) :
    IsLinearDeformation H ℌ ↔
      (oneCochainEquiv R g h).symm ℌ ∈ crossedCocycles H 1 ∧ ∀ x y : g, ⁅ℌ x, ℌ y⁆ = 0 := by
  rw [isLinearDeformation_iff, oneCochainEquiv_symm_mem_crossedCocycles_iff]
  exact and_congr_left fun _ ↦ forall_congr' fun x ↦ forall_congr' fun y ↦
    cocycle_eq_iff_deformation_eq H ℌ x y

/-- Under `[Invertible (2 : R)]`, every linear deformation generator `ℌ` of `H` is a `1`-cocycle
in `crossedCocycles H 1`. -/
theorem IsLinearDeformation.mem_crossedCocycles [Invertible (2 : R)] {H : CrossedHom ρ}
    {ℌ : g →ₗ[R] h} (hℌ : IsLinearDeformation H ℌ) :
    (oneCochainEquiv R g h).symm ℌ ∈ crossedCocycles H 1 :=
  ((isLinearDeformation_iff_mem_crossedCocycles H ℌ).mp hℌ).1

/-- Under `[Invertible (2 : R)]`, every linear deformation generator `ℌ` of `H` has pairwise
commuting values in `h`. -/
theorem IsLinearDeformation.lie_eq_zero [Invertible (2 : R)] {H : CrossedHom ρ}
    {ℌ : g →ₗ[R] h} (hℌ : IsLinearDeformation H ℌ) (x y : g) :
    ⁅ℌ x, ℌ y⁆ = 0 :=
  ((isLinearDeformation_iff H ℌ).mp hℌ).2 x y

end LinearDeformation

/-! ### 2. Infinitesimal maps, equivalent deformations, and cohomological invariance -/

section Equivalence

variable {R g h : Type*} [CommRing R] [LieRing g] [LieAlgebra R g] [LieRing h] [LieAlgebra R h]
variable {ρ : g →ₗ⁅R⁆ LieDerivation R h h}

/-- The linear endomorphism `Id_g + t • ad_x` on `g`. -/
def idAddAd (x : g) (t : R) : g →ₗ[R] g :=
  LinearMap.id + t • (LieDerivation.ad R g x).toLinearMap

/-- Definitional formula for `idAddAd`. -/
theorem idAddAd_def (x : g) (t : R) :
    idAddAd x t = LinearMap.id + t • (LieDerivation.ad R g x).toLinearMap := rfl

@[simp, grind =] theorem idAddAd_apply (x : g) (t : R) (y : g) :
    idAddAd x t y = y + t • ⁅x, y⁆ := by simp [idAddAd_def]

@[simp] theorem idAddAd_zero_left (t : R) : idAddAd (0 : g) t = LinearMap.id := by ext y; simp
@[simp] theorem idAddAd_zero_right (x : g) : idAddAd x (0 : R) = LinearMap.id := by ext y; simp

/-- The linear endomorphism `Id_h + t • ρ(x)` on `h`. -/
def idAddAct (ρ : g →ₗ⁅R⁆ LieDerivation R h h) (x : g) (t : R) : h →ₗ[R] h :=
  LinearMap.id + t • (ρ x).toLinearMap

/-- Definitional formula for `idAddAct`. -/
theorem idAddAct_def (ρ : g →ₗ⁅R⁆ LieDerivation R h h) (x : g) (t : R) :
    idAddAct ρ x t = LinearMap.id + t • (ρ x).toLinearMap := rfl

@[simp, grind =] theorem idAddAct_apply (ρ : g →ₗ⁅R⁆ LieDerivation R h h) (x : g) (t : R) (u : h) :
    idAddAct ρ x t u = u + t • ρ x u := by simp [idAddAct_def]

@[simp] theorem idAddAct_zero_left (ρ : g →ₗ⁅R⁆ LieDerivation R h h) (t : R) :
    idAddAct ρ 0 t = LinearMap.id := by ext u; simp

@[simp] theorem idAddAct_zero_right (ρ : g →ₗ⁅R⁆ LieDerivation R h h) (x : g) :
    idAddAct ρ x (0 : R) = LinearMap.id := by ext u; simp

private lemma idAddAd_lie_defect (x : g) (t : R) (y z : g) :
    ⁅idAddAd x t y, idAddAd x t z⁆ - idAddAd x t ⁅y, z⁆ = (t * t) • ⁅⁅x, y⁆, ⁅x, z⁆⁆ := by
  simp only [idAddAd_apply, add_lie, lie_add, smul_lie, lie_smul, smul_smul, smul_add,
    leibniz_lie x y z]
  abel

private lemma idAddAct_lie_defect (ρ : g →ₗ⁅R⁆ LieDerivation R h h) (x : g) (t : R) (u v : h) :
    ⁅idAddAct ρ x t u, idAddAct ρ x t v⁆ - idAddAct ρ x t ⁅u, v⁆ =
      (t * t) • ⁅ρ x u, ρ x v⁆ := by
  have hder : ρ x ⁅u, v⁆ = ⁅ρ x u, v⁆ + ⁅u, ρ x v⁆ := by
    rw [LieDerivation.apply_lie_eq_sub, ← lie_skew (ρ x u) v]; abel
  simp only [idAddAct_apply, add_lie, lie_add, smul_lie, lie_smul, smul_smul, smul_add, hder]
  abel

private lemma idAddAct_action_defect (ρ : g →ₗ⁅R⁆ LieDerivation R h h) (x : g) (t : R) (y : g)
    (u : h) :
    ρ (idAddAd x t y) (idAddAct ρ x t u) - idAddAct ρ x t (ρ y u) =
      (t * t) • ρ ⁅x, y⁆ (ρ x u) := by
  have hlie : ρ ⁅x, y⁆ u = ρ x (ρ y u) - ρ y (ρ x u) := by
    rw [LieHom.map_lie, LieDerivation.lie_apply]
  simp only [idAddAd_apply, idAddAct_apply, map_add, map_smul, LieDerivation.add_apply,
    LieDerivation.smul_apply, smul_add, smul_smul, hlie, smul_sub]
  abel

/-- Over any commutative ring `R`, `Id_g + t • ad_x` preserves Lie brackets for all `t : R` if and
only if `⁅⁅x, y⁆, ⁅x, z⁆⁆ = 0` for all `y z : g`. -/
theorem forall_idAddAd_map_lie_iff (x : g) :
    (∀ (t : R) (y z : g), idAddAd x t ⁅y, z⁆ = ⁅idAddAd x t y, idAddAd x t z⁆) ↔
      ∀ y z : g, ⁅⁅x, y⁆, ⁅x, z⁆⁆ = 0 := by
  refine ⟨fun h y z ↦ ?_, fun h t y z ↦ eq_of_sub_eq_zero ?_⟩
  · have h1 := idAddAd_lie_defect x (1 : R) y z
    rw [h 1 y z, sub_self, one_mul, one_smul] at h1; exact h1.symm
  · rw [← neg_eq_zero, neg_sub, idAddAd_lie_defect, h y z, smul_zero]

/-- Over any commutative ring `R`, `Id_h + t • ρ(x)` preserves Lie brackets for all `t : R` if and
only if `⁅ρ x u, ρ x v⁆ = 0` for all `u v : h`. -/
theorem forall_idAddAct_map_lie_iff (ρ : g →ₗ⁅R⁆ LieDerivation R h h) (x : g) :
    (∀ (t : R) (u v : h), idAddAct ρ x t ⁅u, v⁆ = ⁅idAddAct ρ x t u, idAddAct ρ x t v⁆) ↔
      ∀ u v : h, ⁅ρ x u, ρ x v⁆ = 0 := by
  refine ⟨fun h u v ↦ ?_, fun h t u v ↦ eq_of_sub_eq_zero ?_⟩
  · have h1 := idAddAct_lie_defect ρ x (1 : R) u v
    rw [h 1 u v, sub_self, one_mul, one_smul] at h1; exact h1.symm
  · rw [← neg_eq_zero, neg_sub, idAddAct_lie_defect, h u v, smul_zero]

/-- Over any commutative ring `R`, `(Id_g + t • ad_x, Id_h + t • ρ(x))` intertwines `ρ` for all
`t : R` if and only if `ρ ⁅x, y⁆ (ρ x u) = 0` for all `y : g` and `u : h`. -/
theorem forall_idAddAct_action_comm_iff (ρ : g →ₗ⁅R⁆ LieDerivation R h h) (x : g) :
    (∀ (t : R) (y : g) (u : h), idAddAct ρ x t (ρ y u) = ρ (idAddAd x t y) (idAddAct ρ x t u)) ↔
      ∀ (y : g) (u : h), ρ ⁅x, y⁆ (ρ x u) = 0 := by
  refine ⟨fun h y u ↦ ?_, fun h t y u ↦ eq_of_sub_eq_zero ?_⟩
  · have h1 := idAddAct_action_defect ρ x (1 : R) y u
    rw [h 1 y u, sub_self, one_mul, one_smul] at h1; exact h1.symm
  · rw [← neg_eq_zero, neg_sub, idAddAct_action_defect, h y u, smul_zero]

private lemma comp_comm_defect (H : CrossedHom ρ) (ℌ₁ ℌ₂ : g →ₗ[R] h) (x : g) (t : R) (y : g) :
    idAddAct ρ x t ((H.toLinearMap + t • ℌ₂) y) - (H.toLinearMap + t • ℌ₁) (idAddAd x t y) =
      t • ((ℌ₂ y - ℌ₁ y) + (ρ y (H x) + ⁅H y, H x⁆)) + (t * t) • (ρ x (ℌ₂ y) - ℌ₁ ⁅x, y⁆) := by
  have hHxy : H ⁅x, y⁆ = ρ x (H y) - ρ y (H x) - ⁅H y, H x⁆ := by
    rw [H.map_lie_crossed x y, ← lie_skew (H y) (H x)]; abel
  simp only [idAddAct_apply, idAddAd_apply, LinearMap.add_apply, LinearMap.smul_apply,
    CrossedHom.coe_toLinearMap, map_add, map_smul, smul_add, smul_sub, smul_smul, hHxy]
  abel

/-- Two linear deformations `H + t • ℌ₁` and `H + t • ℌ₂` of `H : CrossedHom ρ` are *equivalent*
if both are linear deformations and there exists `x : g` such that `(Id_g + t • ad_x,
Id_h + t • ρ(x))` is a morphism of crossed homomorphisms from `H + t • ℌ₂` to `H + t • ℌ₁` for
every `t : R`. -/
def IsEquivalentLinearDeformation (H : CrossedHom ρ) (ℌ₁ ℌ₂ : g →ₗ[R] h) : Prop :=
  IsLinearDeformation H ℌ₁ ∧ IsLinearDeformation H ℌ₂ ∧
    ∃ x : g, ∀ t : R,
      ∃ f : CrossedHom.Hom ρ (H.toLinearMap + t • ℌ₂) ρ (H.toLinearMap + t • ℌ₁),
        f.dom.toLinearMap = idAddAd x t ∧ f.cod.toLinearMap = idAddAct ρ x t

/-- Definitional formula for `IsEquivalentLinearDeformation`. -/
theorem isEquivalentLinearDeformation_def (H : CrossedHom ρ) (ℌ₁ ℌ₂ : g →ₗ[R] h) :
    IsEquivalentLinearDeformation H ℌ₁ ℌ₂ ↔
      IsLinearDeformation H ℌ₁ ∧ IsLinearDeformation H ℌ₂ ∧
        ∃ x : g, ∀ t : R,
          ∃ f : CrossedHom.Hom ρ (H.toLinearMap + t • ℌ₂) ρ (H.toLinearMap + t • ℌ₁),
            f.dom.toLinearMap = idAddAd x t ∧ f.cod.toLinearMap = idAddAct ρ x t :=
  Iff.rfl

/-- Every linear deformation is equivalent to itself (witnessed by `x = 0`). -/
theorem IsLinearDeformation.isEquivalentLinearDeformation_refl {H : CrossedHom ρ} {ℌ : g →ₗ[R] h}
    (hℌ : IsLinearDeformation H ℌ) :
    IsEquivalentLinearDeformation H ℌ ℌ := by
  refine ⟨hℌ, hℌ, 0, fun t ↦ ⟨CrossedHom.Hom.id ρ (H.toLinearMap + t • ℌ), ?_, ?_⟩⟩
  · ext y; simp
  · ext u; simp

/-- A linear deformation `H + t • ℌ` of `H : CrossedHom ρ` is *trivial* if it is equivalent to the
undeformed family `H = H + t • 0`, meaning `(Id_g + t • ad_x, Id_h + t • ρ(x))` is a morphism
from `H + t • ℌ` to `H` for some `x : g`. -/
def IsTrivialLinearDeformation (H : CrossedHom ρ) (ℌ : g →ₗ[R] h) : Prop :=
  IsEquivalentLinearDeformation H 0 ℌ

/-- Definitional formula for `IsTrivialLinearDeformation`. -/
theorem isTrivialLinearDeformation_def (H : CrossedHom ρ) (ℌ : g →ₗ[R] h) :
    IsTrivialLinearDeformation H ℌ ↔ IsEquivalentLinearDeformation H 0 ℌ :=
  Iff.rfl

/-- The zero deformation is always trivial. -/
@[simp, grind .]
theorem isTrivialLinearDeformation_zero (H : CrossedHom ρ) : IsTrivialLinearDeformation H 0 :=
  (isLinearDeformation_zero H).isEquivalentLinearDeformation_refl

/-- Explicit equation-by-equation characterization of equivalent linear deformations under
`[Invertible (2 : R)]`. -/
theorem isEquivalentLinearDeformation_iff [Invertible (2 : R)] (H : CrossedHom ρ)
    (ℌ₁ ℌ₂ : g →ₗ[R] h) :
    IsEquivalentLinearDeformation H ℌ₁ ℌ₂ ↔
      IsLinearDeformation H ℌ₁ ∧ IsLinearDeformation H ℌ₂ ∧
      ∃ x : g,
        (∀ y z : g, ⁅⁅x, y⁆, ⁅x, z⁆⁆ = 0) ∧
        (∀ u v : h, ⁅ρ x u, ρ x v⁆ = 0) ∧
        (∀ (y : g) (u : h), ρ ⁅x, y⁆ (ρ x u) = 0) ∧
        (∀ y : g, ℌ₂ y - ℌ₁ y = -ρ y (H x) - ⁅H y, H x⁆) ∧
        (∀ y : g, ℌ₁ ⁅x, y⁆ = ρ x (ℌ₂ y)) := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ exists_congr fun x ↦ ?_
  constructor
  · intro hf
    have hdom_lie : ∀ (t : R) (y z : g), idAddAd x t ⁅y, z⁆ = ⁅idAddAd x t y, idAddAd x t z⁆ :=
      fun t y z ↦ by
        obtain ⟨f, hdom, _⟩ := hf t
        have h1 : ∀ w, f.dom w = idAddAd x t w := fun w ↦ congrArg (fun L : g →ₗ[R] g ↦ L w) hdom
        simpa only [h1] using f.dom.map_lie y z
    have hcod_lie : ∀ (t : R) (u v : h),
        idAddAct ρ x t ⁅u, v⁆ = ⁅idAddAct ρ x t u, idAddAct ρ x t v⁆ := fun t u v ↦ by
      obtain ⟨f, _, hcod⟩ := hf t
      have h1 : ∀ w, f.cod w = idAddAct ρ x t w := fun w ↦ congrArg (fun L : h →ₗ[R] h ↦ L w) hcod
      simpa only [h1] using f.cod.map_lie u v
    have hact : ∀ (t : R) (y : g) (u : h),
        idAddAct ρ x t (ρ y u) = ρ (idAddAd x t y) (idAddAct ρ x t u) := fun t y u ↦ by
      obtain ⟨f, hdom, hcod⟩ := hf t
      have h1 : ∀ w, f.dom w = idAddAd x t w := fun w ↦ congrArg (fun L : g →ₗ[R] g ↦ L w) hdom
      have h2 : ∀ w, f.cod w = idAddAct ρ x t w := fun w ↦ congrArg (fun L : h →ₗ[R] h ↦ L w) hcod
      simpa only [h1, h2] using f.action_comm y u
    have hcomp : ∀ y : g,
        ((ℌ₂ y - ℌ₁ y) + (ρ y (H x) + ⁅H y, H x⁆) = 0) ∧ (ρ x (ℌ₂ y) - ℌ₁ ⁅x, y⁆ = 0) :=
      fun y ↦ extract_linear_quad fun t ↦ by
        obtain ⟨f, hdom, hcod⟩ := hf t
        have h1 : f.dom y = idAddAd x t y := congrArg (fun L : g →ₗ[R] g ↦ L y) hdom
        have h2 : f.cod ((H.toLinearMap + t • ℌ₂) y) =
            idAddAct ρ x t ((H.toLinearMap + t • ℌ₂) y) :=
          congrArg (fun L : h →ₗ[R] h ↦ L _) hcod
        have hc := f.comp_comm y
        rw [h1, h2] at hc
        rw [← comp_comm_defect H ℌ₁ ℌ₂ x t y, ← hc, sub_self]
    refine ⟨(forall_idAddAd_map_lie_iff x).mp hdom_lie,
      (forall_idAddAct_map_lie_iff ρ x).mp hcod_lie,
      (forall_idAddAct_action_comm_iff ρ x).mp hact,
      fun y ↦ eq_of_sub_eq_zero (by rw [← (hcomp y).1]; abel),
      fun y ↦ (sub_eq_zero.mp (hcomp y).2).symm⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩ t
    refine ⟨{
      dom := ⟨idAddAd x t, fun {y z} ↦ (forall_idAddAd_map_lie_iff x).mpr h1 t y z⟩
      cod := ⟨idAddAct ρ x t, fun {u v} ↦ (forall_idAddAct_map_lie_iff ρ x).mpr h2 t u v⟩
      comp_comm := fun y ↦ by
        apply eq_of_sub_eq_zero
        rw [← neg_eq_zero, neg_sub]
        change idAddAct ρ x t ((H.toLinearMap + t • ℌ₂) y) -
          (H.toLinearMap + t • ℌ₁) (idAddAd x t y) = 0
        rw [comp_comm_defect, h4 y, h5 y, sub_self, smul_zero, add_zero]
        have hlin : -ρ y (H x) - ⁅H y, H x⁆ + (ρ y (H x) + ⁅H y, H x⁆) = 0 := by abel
        rw [hlin, smul_zero]
      action_comm := fun y u ↦ (forall_idAddAct_action_comm_iff ρ x).mpr h3 t y u
    }, rfl, rfl⟩

/-- Equivalent linear deformations `H + t • ℌ₁` and `H + t • ℌ₂` define the same cohomology class
in `H^1(g, h) = Z^1(g, h) / B^1(g, h)`. -/
theorem IsEquivalentLinearDeformation.cohomologyClass_eq [Invertible (2 : R)] {H : CrossedHom ρ}
    {ℌ₁ ℌ₂ : g →ₗ[R] h} (heq : IsEquivalentLinearDeformation H ℌ₁ ℌ₂) :
    crossedCohomologyMk H 1 ⟨(oneCochainEquiv R g h).symm ℌ₁, heq.1.mem_crossedCocycles⟩ =
      crossedCohomologyMk H 1 ⟨(oneCochainEquiv R g h).symm ℌ₂, heq.2.1.mem_crossedCocycles⟩ := by
  obtain ⟨_, _, x, _, _, _, h4, _⟩ := (isEquivalentLinearDeformation_iff H ℌ₁ ℌ₂).mp heq
  rw [cohomologyClass_one_eq_iff]
  refine ⟨H x, fun y ↦ ?_⟩
  simp only [oneCochainEquiv_symm_apply, Matrix.cons_val_zero]
  have hy := h4 y
  have hsub : ℌ₁ y - ℌ₂ y = -(ℌ₂ y - ℌ₁ y) := by abel
  rw [hsub, hy]
  abel

end Equivalence

/-! ### 3. Nijenhuis elements, conjugation pullback, and trivial linear deformations -/

section Nijenhuis

variable {R g h : Type*} [CommRing R] [LieRing g] [LieAlgebra R g] [LieRing h] [LieAlgebra R h]
variable {ρ : g →ₗ⁅R⁆ LieDerivation R h h}

/-- An element `x : g` is a *Nijenhuis element* associated to a crossed homomorphism
`H : CrossedHom ρ` if it satisfies:
1. `⁅⁅x, y⁆, ⁅x, z⁆⁆ = 0` for all `y z : g`;
2. `⁅ρ x u, ρ x v⁆ = 0` for all `u v : h`;
3. `ρ ⁅x, y⁆ (ρ x u) = 0` for all `y : g` and `u : h`;
4. `ρ x (ρ y (H x) + ⁅H y, H x⁆) = 0` for all `y : g`. -/
def IsNijenhuisElem (H : CrossedHom ρ) (x : g) : Prop :=
  (∀ y z : g, ⁅⁅x, y⁆, ⁅x, z⁆⁆ = 0) ∧
  (∀ u v : h, ⁅ρ x u, ρ x v⁆ = 0) ∧
  (∀ (y : g) (u : h), ρ ⁅x, y⁆ (ρ x u) = 0) ∧
  (∀ y : g, ρ x (ρ y (H x) + ⁅H y, H x⁆) = 0)

/-- Definitional formula for `IsNijenhuisElem`. -/
theorem isNijenhuisElem_def (H : CrossedHom ρ) (x : g) :
    IsNijenhuisElem H x ↔
      (∀ y z : g, ⁅⁅x, y⁆, ⁅x, z⁆⁆ = 0) ∧
      (∀ u v : h, ⁅ρ x u, ρ x v⁆ = 0) ∧
      (∀ (y : g) (u : h), ρ ⁅x, y⁆ (ρ x u) = 0) ∧
      (∀ y : g, ρ x (ρ y (H x) + ⁅H y, H x⁆) = 0) :=
  Iff.rfl

/-- Zero is always a Nijenhuis element for any crossed homomorphism `H`. -/
@[simp, grind .] theorem isNijenhuisElem_zero (H : CrossedHom ρ) : IsNijenhuisElem H 0 :=
  ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ ↦ by simp⟩

/-- The set `Nij(H)` of Nijenhuis elements associated to a crossed homomorphism `H`. -/
def nijenhuisSet (H : CrossedHom ρ) : Set g := { x | IsNijenhuisElem H x }

/-- Definitional formula for `nijenhuisSet`. -/
theorem nijenhuisSet_def (H : CrossedHom ρ) : nijenhuisSet H = { x | IsNijenhuisElem H x } := rfl

@[simp, grind =] theorem mem_nijenhuisSet_iff (H : CrossedHom ρ) (x : g) :
    x ∈ nijenhuisSet H ↔ IsNijenhuisElem H x := Iff.rfl

/-- Zero always belongs to `nijenhuisSet H`. -/
@[grind .] theorem zero_mem_nijenhuisSet (H : CrossedHom ρ) : (0 : g) ∈ nijenhuisSet H :=
  isNijenhuisElem_zero H

/-- Given equivariant Lie algebra automorphisms `φg : g ≃ₗ⁅R⁆ g` and `φh : h ≃ₗ⁅R⁆ h` with
respect to `ρ`, conjugating `H : CrossedHom ρ` to `φh⁻¹ ∘ H ∘ φg` yields a bundled
`CrossedHom ρ` (built directly on `IsCrossedHom.pullback_equiv`). -/
def CrossedHom.conjPullback (H : CrossedHom ρ) (φg : g ≃ₗ⁅R⁆ g) (φh : h ≃ₗ⁅R⁆ h)
    (hφ : ∀ (x : g) (u : h), φh (ρ x u) = ρ (φg x) (φh u)) : CrossedHom ρ :=
  (H.isCrossedHom.pullback_equiv φg φh hφ).toCrossedHom

/-- Definitional formula for `CrossedHom.conjPullback`. -/
theorem CrossedHom.conjPullback_def (H : CrossedHom ρ) (φg : g ≃ₗ⁅R⁆ g) (φh : h ≃ₗ⁅R⁆ h)
    (hφ : ∀ (x : g) (u : h), φh (ρ x u) = ρ (φg x) (φh u)) :
    CrossedHom.conjPullback H φg φh hφ = (H.isCrossedHom.pullback_equiv φg φh hφ).toCrossedHom :=
  rfl

@[simp, grind =] theorem CrossedHom.conjPullback_apply (H : CrossedHom ρ) (φg : g ≃ₗ⁅R⁆ g)
    (φh : h ≃ₗ⁅R⁆ h) (hφ : ∀ (x : g) (u : h), φh (ρ x u) = ρ (φg x) (φh u)) (x : g) :
    CrossedHom.conjPullback H φg φh hφ x = φh.symm (H (φg x)) := rfl

private lemma crossedDiffLinearZero_neg_eq (H : CrossedHom ρ) (x y : g) :
    crossedDiffLinearZero H (-H x) y = H ⁅x, y⁆ - ρ x (H y) := by
  rw [crossedDiffLinearZero_apply, map_neg, lie_neg, H.map_lie_crossed x y,
    ← lie_skew (H y) (H x)]
  abel

private lemma IsNijenhuisElem.rho_crossedDiffLinearZero_neg {H : CrossedHom ρ} {x : g}
    (hx : IsNijenhuisElem H x) (y : g) :
    ρ x (crossedDiffLinearZero H (-H x) y) = 0 := by
  rw [crossedDiffLinearZero_apply, map_neg, lie_neg, ← neg_add, map_neg, neg_eq_zero]
  exact hx.2.2.2 y

/-- Purely algebraic vanishing of pairwise brackets `⁅ℌ y, ℌ z⁆ = 0` for `ℌ = d_{ρ_H}(-H x)` and
any Nijenhuis element `x`, over an arbitrary commutative ring `R`. -/
theorem IsNijenhuisElem.lie_crossedDiffLinearZero_neg_eq_zero {H : CrossedHom ρ} {x : g}
    (hx : IsNijenhuisElem H x) (y z : g) :
    ⁅crossedDiffLinearZero H (-H x) y, crossedDiffLinearZero H (-H x) z⁆ = 0 := by
  set ℌ := crossedDiffLinearZero H (-H x)
  have hρℌ : ∀ w : g, ρ x (ℌ w) = 0 := hx.rho_crossedDiffLinearZero_neg
  have hℌ_eq : ∀ w : g, ℌ w = H ⁅x, w⁆ - ρ x (H w) := crossedDiffLinearZero_neg_eq H x
  have hder : ∀ a b : h, ρ x ⁅a, b⁆ = ⁅ρ x a, b⁆ + ⁅a, ρ x b⁆ := fun a b ↦ by
    rw [LieDerivation.apply_lie_eq_sub, ← lie_skew (ρ x a) b]; abel
  have hcomm_act : ∀ (a : g) (u : h), ρ ⁅x, a⁆ u = ρ x (ρ a u) - ρ a (ρ x u) := fun a u ↦ by
    rw [LieHom.map_lie, LieDerivation.lie_apply]
  -- Apply `H` to `⁅⁅x, y⁆, ⁅x, z⁆⁆ = 0`.
  have hH0 : ρ ⁅x, y⁆ (H ⁅x, z⁆) - ρ ⁅x, z⁆ (H ⁅x, y⁆) + ⁅H ⁅x, y⁆, H ⁅x, z⁆⁆ = 0 := by
    rw [← H.map_lie_crossed ⁅x, y⁆ ⁅x, z⁆, hx.1 y z, _root_.map_zero]
  -- Simplify `ρ ⁅x, a⁆ (H ⁅x, b⁆)` via `H ⁅x, b⁆ = ℌ b + ρ x (H b)` and `ρ x (ℌ b) = 0`.
  have hact_simp : ∀ a b : g, ρ ⁅x, a⁆ (H ⁅x, b⁆) = ρ x (ρ a (ℌ b)) := fun a b ↦ by
    have hsplit : H ⁅x, b⁆ = ℌ b + ρ x (H b) := by rw [hℌ_eq b]; abel
    rw [hsplit, map_add, hx.2.2.1 a (H b), add_zero, hcomm_act a (ℌ b), hρℌ b, map_zero,
      sub_zero]
  -- Simplify `⁅H ⁅x, a⁆, ρ x (H b)⁆ = ρ x ⁅ℌ a, H b⁆` via `hder`.
  have hlie_simp : ∀ a b : g, ⁅H ⁅x, a⁆, ρ x (H b)⁆ = ρ x ⁅ℌ a, H b⁆ := fun a b ↦ by
    have hsplit : H ⁅x, a⁆ = ℌ a + ρ x (H a) := by rw [hℌ_eq a]; abel
    rw [hsplit, add_lie, hx.2.1 (H a) (H b), add_zero, hder (ℌ a) (H b), hρℌ a, zero_lie,
      zero_add]
  have hlie_simp_swap : ∀ a b : g, ⁅ρ x (H a), H ⁅x, b⁆⁆ = ρ x ⁅H a, ℌ b⁆ := fun a b ↦ by
    rw [← lie_skew (ρ x (H a)) (H ⁅x, b⁆), hlie_simp b a, ← map_neg, lie_skew (H a) (ℌ b)]
  have hexp : ⁅ℌ y, ℌ z⁆ =
      ⁅H ⁅x, y⁆, H ⁅x, z⁆⁆ - ⁅H ⁅x, y⁆, ρ x (H z)⁆ - ⁅ρ x (H y), H ⁅x, z⁆⁆ +
        ⁅ρ x (H y), ρ x (H z)⁆ := by
    rw [hℌ_eq y, hℌ_eq z, sub_lie, lie_sub, lie_sub]
    abel
  have hcoc_yz : ρ y (ℌ z) - ρ z (ℌ y) + ⁅H y, ℌ z⁆ - ⁅H z, ℌ y⁆ = ℌ ⁅y, z⁆ :=
    sub_eq_zero.mp ((oneCochainEquiv_symm_mem_crossedCocycles_iff H).mp
      (crossedDiffLinearZero_mem_cocycles H (-H x)) y z)
  have hbr : ⁅H ⁅x, y⁆, H ⁅x, z⁆⁆ = ρ x (ρ z (ℌ y)) - ρ x (ρ y (ℌ z)) := by
    rw [hact_simp y z, hact_simp z y] at hH0
    exact eq_of_sub_eq_zero (by rw [← hH0]; abel)
  rw [hexp, hbr, hlie_simp y z, hlie_simp_swap y z, hx.2.1 (H y) (H z), add_zero,
    ← lie_skew (ℌ y) (H z), map_neg]
  have hcomb : ρ x (ρ z (ℌ y)) - ρ x (ρ y (ℌ z)) - -(ρ x ⁅H z, ℌ y⁆) - ρ x ⁅H y, ℌ z⁆ =
      -ρ x (ρ y (ℌ z) - ρ z (ℌ y) + ⁅H y, ℌ z⁆ - ⁅H z, ℌ y⁆) := by
    simp only [map_sub, map_add]
    abel
  rw [hcomb, hcoc_yz, hρℌ ⁅y, z⁆, neg_zero]

/-- Over any commutative ring `R`, for any Nijenhuis element `x ∈ Nij(H)`,
`ℌ := d_{ρ_H}(-H x)` generates a linear deformation of `H`. -/
theorem IsNijenhuisElem.isLinearDeformation_crossedDiffLinearZero_neg {H : CrossedHom ρ} {x : g}
    (hx : IsNijenhuisElem H x) :
    IsLinearDeformation H (crossedDiffLinearZero H (-H x)) :=
  isLinearDeformation_of_cocycle_and_abelian (crossedDiffLinearZero_mem_cocycles H (-H x))
    hx.lie_crossedDiffLinearZero_neg_eq_zero

/-- Over any commutative ring `R`, for any Nijenhuis element `x ∈ Nij(H)`, the linear deformation
generated by `d_{ρ_H}(-H x)` is trivial. -/
theorem IsNijenhuisElem.isTrivialLinearDeformation_crossedDiffLinearZero_neg {H : CrossedHom ρ}
    {x : g} (hx : IsNijenhuisElem H x) :
    IsTrivialLinearDeformation H (crossedDiffLinearZero H (-H x)) := by
  set ℌ := crossedDiffLinearZero H (-H x)
  refine ⟨isLinearDeformation_zero H, hx.isLinearDeformation_crossedDiffLinearZero_neg, x,
    fun t ↦ ?_⟩
  refine ⟨{
    dom := ⟨idAddAd x t, fun {y z} ↦ (forall_idAddAd_map_lie_iff x).mpr hx.1 t y z⟩
    cod := ⟨idAddAct ρ x t, fun {u v} ↦ (forall_idAddAct_map_lie_iff ρ x).mpr hx.2.1 t u v⟩
    comp_comm := fun y ↦ by
      apply eq_of_sub_eq_zero
      rw [← neg_eq_zero, neg_sub]
      change idAddAct ρ x t ((H.toLinearMap + t • ℌ) y) -
        (H.toLinearMap + t • (0 : g →ₗ[R] h)) (idAddAd x t y) = 0
      rw [comp_comm_defect, hx.rho_crossedDiffLinearZero_neg y]
      simp only [LinearMap.zero_apply, sub_zero, smul_zero, add_zero]
      have hlin : ℌ y + (ρ y (H x) + ⁅H y, H x⁆) = 0 := by
        rw [crossedDiffLinearZero_apply, map_neg, lie_neg]; abel
      rw [hlin, smul_zero]
    action_comm := fun y u ↦ (forall_idAddAct_action_comm_iff ρ x).mpr hx.2.2.1 t y u
  }, rfl, rfl⟩

/-- Complete characterization of trivial linear deformations under `[Invertible (2 : R)]`:
`ℌ` generates a trivial linear deformation of `H` if and only if `ℌ = d_{ρ_H}(-H x)` for some
Nijenhuis element `x ∈ Nij(H)`. -/
theorem isTrivialLinearDeformation_iff [Invertible (2 : R)] (H : CrossedHom ρ) (ℌ : g →ₗ[R] h) :
    IsTrivialLinearDeformation H ℌ ↔
      ∃ x : g, IsNijenhuisElem H x ∧ ℌ = crossedDiffLinearZero H (-H x) := by
  refine ⟨fun htriv ↦ ?_,
    fun ⟨x, hx, hℌ⟩ ↦ hℌ ▸ hx.isTrivialLinearDeformation_crossedDiffLinearZero_neg⟩
  obtain ⟨_, _, x, h1, h2, h3, h4, h5⟩ := (isEquivalentLinearDeformation_iff H 0 ℌ).mp htriv
  have h4' : ∀ y : g, ℌ y = -ρ y (H x) - ⁅H y, H x⁆ := fun y ↦ by simpa using h4 y
  refine ⟨x, ⟨h1, h2, h3, fun y ↦ ?_⟩, LinearMap.ext fun y ↦ ?_⟩
  · have hy5 : 0 = ρ x (ℌ y) := by simpa using h5 y
    rw [show ρ y (H x) + ⁅H y, H x⁆ = -(ℌ y) by rw [h4' y]; abel, map_neg, ← hy5, neg_zero]
  · rw [h4' y, crossedDiffLinearZero_apply, map_neg, lie_neg]; abel

end Nijenhuis

end LieAlgebra

end Papers.arxiv_1908_02549

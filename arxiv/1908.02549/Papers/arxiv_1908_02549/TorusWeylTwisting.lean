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

public import TauCeti.Algebra.Polynomial.Laurent.Basic
public import Papers.arxiv_1908_02549.TorusWitt

/-!
# Laurent Weyl Algebras and `(p, q)`-Twisting Functors on Toral Witt Algebras

This module formalizes the Laurent Weyl algebra functor (Corollary 4.4, ll. 1163–1174) and the
rank-`1` `(p, q)`-crossed homomorphism and twisting endofunctor (Corollary 4.6, ll. 1176–1199) of
Section 4.1 of Y. Pei, Y. Sheng, R. Tang, and K. Zhao, *Actions of monoidal categories and
representations of Cartan type Lie algebras* (`arXiv:1908.02549v3`), over arbitrary commutative
rings `R` and any finite index type `ι` (`[Fintype ι]`):

1. **Laurent Weyl algebra and Shen–Larsson–Liu–Lu–Zhao functor** (Cor. 4.4):
   `LaurentWeylAlgebra R ι := EnvelopingAlgebra R (LaurentPoly R ι) (ToralWitt R ι)`, canonical
   Weyl generators `weylX`, `weylXInv`, `weylPartial` and commutation relations, `R`-algebra
   generation `adjoin_weylGenerators_eq_top`, representation restriction `weylRepToWittRep`, and
   functor `toralWittWeylFunctor`.
2. **Rank-`1` `(p, q)`-crossed homomorphism and twisting endofunctor** (Cor. 4.6):
   `evalLaurentCoord`, `hpqLinear`, `hpqLinear_gen`, `hpqDerivation`, `hpqCrossedHom`,
   `baseAbelianLieAction`, `hpqBaseCrossedHom`, semidirect graph homomorphism
   `hpqSemiDirectWeakHom`, `WeakRep.twistHPQ`, `toralWittFunctorPQ`, natural isomorphism
   `toralWittFunctorPQIso`, and `[Nontrivial R] [Nonempty ι]` witness
   `hpqCrossedHom_zero_one_ne_zero`.

All declarations in this module are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1908_02549.LaurentWeylAlgebra`, `Papers.arxiv_1908_02549.weylX`,
  `Papers.arxiv_1908_02549.weylXInv`, `Papers.arxiv_1908_02549.weylPartial`,
  `Papers.arxiv_1908_02549.weylPartial_comm`,
  `Papers.arxiv_1908_02549.weylPartial_mul_weylX_sub`,
  `Papers.arxiv_1908_02549.adjoin_weylGenerators_eq_top`,
  `Papers.arxiv_1908_02549.weylRepToWittRep`, `Papers.arxiv_1908_02549.isRep_weylRepToWittRep`,
  `Papers.arxiv_1908_02549.toralWittWeylFunctor`
- `Papers.arxiv_1908_02549.evalLaurentCoord`, `Papers.arxiv_1908_02549.hpqLinear`,
  `Papers.arxiv_1908_02549.hpqLinear_gen`, `Papers.arxiv_1908_02549.hpqDerivation`,
  `Papers.arxiv_1908_02549.hpqCrossedHom`, `Papers.arxiv_1908_02549.baseAbelianLieAction`,
  `Papers.arxiv_1908_02549.hpqBaseCrossedHom`, `Papers.arxiv_1908_02549.hpqSemiDirectWeakHom`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.WeakRep.extendBaseAbelian`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.WeakRep.twistHPQ`,
  `Papers.arxiv_1908_02549.toralWittFunctorPQ`, `Papers.arxiv_1908_02549.shenLarssonHPQEquiv`,
  `Papers.arxiv_1908_02549.toralWittFunctorPQIso`,
  `Papers.arxiv_1908_02549.hpqCrossedHom_zero_one_ne_zero`

## Source correspondence

- Laurent Weyl algebra `𝒜_n` and Corollary 4.4 (Sec. 4.1, ll. 1163–1174): `LaurentWeylAlgebra`,
  `weylX`, `weylXInv`, `weylPartial`, `weylPartial_comm`, `weylPartial_mul_weylX_sub`,
  `adjoin_weylGenerators_eq_top`, `weylRepToWittRep`, `isRep_weylRepToWittRep`,
  `toralWittWeylFunctor`.
- `(p, q)`-crossed homomorphism `H_{p,q}` and Corollary 4.6 (`\label{cor-5.6}`, Sec. 4.1,
  ll. 1176–1199): `evalLaurentCoord`, `hpqLinear`, `hpqLinear_gen`, `hpqDerivation`,
  `hpqCrossedHom`, `baseAbelianLieAction`, `hpqBaseCrossedHom`, `hpqSemiDirectWeakHom`,
  `LieRinehartAlgebra.WeakRep.extendBaseAbelian`, `LieRinehartAlgebra.WeakRep.twistHPQ`,
  `toralWittFunctorPQ`, `shenLarssonHPQEquiv`, `toralWittFunctorPQIso`,
  `hpqCrossedHom_zero_one_ne_zero`.
-/

@[expose] public section

namespace Papers.arxiv_1908_02549

universe r v w w₁ w₂

open CategoryTheory _root_.Papers.arxiv_1908_02549.LieRinehartAlgebra
open _root_.LieRinehartRing _root_.LieRinehartAlgebra _root_.LieAlgebra
open scoped TensorProduct _root_.LieRinehartAlgebra

/-! ### 1. Laurent Weyl algebra `LaurentWeylAlgebra` and Shen–Larsson–Liu–Lu–Zhao functor -/

/-- Laurent Weyl algebra `𝒜_ι = R[x_i^{±1}, ∂_i]`, defined as the universal enveloping algebra
`_root_.LieRinehartAlgebra.EnvelopingAlgebra R (LaurentPoly R ι) (ToralWitt R ι)`. -/
abbrev LaurentWeylAlgebra (R ι : Type*) [CommRing R] [Fintype ι] :=
  _root_.LieRinehartAlgebra.EnvelopingAlgebra R (LaurentPoly R ι) (ToralWitt R ι)

section WeylAlgebra
variable {R : Type r} {ι : Type v} [CommRing R] [Fintype ι]

/-- Coordinate generator `x_i` inside `LaurentWeylAlgebra R ι`. -/
noncomputable def weylX (i : ι) : LaurentWeylAlgebra R ι :=
  _root_.LieRinehartAlgebra.EnvelopingAlgebra.ιA R (LaurentPoly R ι) (ToralWitt R ι)
    (laurentCoord i)

/-- Inverse coordinate generator `x_i⁻¹` inside `LaurentWeylAlgebra R ι`. -/
noncomputable def weylXInv (i : ι) : LaurentWeylAlgebra R ι :=
  _root_.LieRinehartAlgebra.EnvelopingAlgebra.ιA R (LaurentPoly R ι) (ToralWitt R ι)
    (laurentCoordInv i)

/-- Partial differential generator `∂_i = x_i⁻¹ d_i` inside `LaurentWeylAlgebra R ι`. -/
noncomputable def weylPartial [DecidableEq ι] (i : ι) : LaurentWeylAlgebra R ι :=
  _root_.LieRinehartAlgebra.EnvelopingAlgebra.ιL R (LaurentPoly R ι) (ToralWitt R ι)
    (laurentCoordInv (R := R) i • GeneralizedWitt.basisVec (hcomm := toralDeriv_comm R ι) i)

@[simp, grind =] theorem weylX_mul_weylXInv (i : ι) :
    weylX (R := R) i * weylXInv i = 1 := by
  rw [weylX, weylXInv, ← map_mul, laurentCoord_mul_inv, map_one]

@[simp, grind =] theorem weylXInv_mul_weylX (i : ι) :
    weylXInv (R := R) i * weylX i = 1 := by
  rw [weylXInv, weylX, ← map_mul, inv_mul_laurentCoord, map_one]

/-- Coordinate generators `weylX i` and `weylX j` commute in `LaurentWeylAlgebra R ι`. -/
theorem weylX_comm (i j : ι) : weylX (R := R) i * weylX j = weylX j * weylX i := by
  rw [weylX, weylX, ← map_mul, mul_comm, map_mul]

/-- Partial differential generators `weylPartial i` and `weylPartial j` commute in
`LaurentWeylAlgebra R ι`. -/
theorem weylPartial_comm [DecidableEq ι] (i j : ι) :
    weylPartial (R := R) i * weylPartial j = weylPartial j * weylPartial i := by
  have hlie : ⁅laurentCoordInv (R := R) i •
        GeneralizedWitt.basisVec (hcomm := toralDeriv_comm R ι) i,
      laurentCoordInv (R := R) j •
        GeneralizedWitt.basisVec (hcomm := toralDeriv_comm R ι) j⁆ = 0 := by
    have h0 : toralWittEquivDer (R := R) (ι := ι) 0 = 0 :=
      toralWittEquivDer.toLinearEquiv.map_zero
    apply (toralWittEquivDer (R := R) (ι := ι)).injective
    rw [toralWittEquivDer.map_lie, h0,
      toralWittEquivDer_inv_smul_basisVec, toralWittEquivDer_inv_smul_basisVec, laurentPDeriv_comm]
  have hι := _root_.LieRinehartAlgebra.EnvelopingAlgebra.ιL_lie
    (R := R) (A := LaurentPoly R ι) (L := ToralWitt R ι)
    (laurentCoordInv (R := R) i • GeneralizedWitt.basisVec (hcomm := toralDeriv_comm R ι) i)
    (laurentCoordInv (R := R) j • GeneralizedWitt.basisVec (hcomm := toralDeriv_comm R ι) j)
  rw [hlie, map_zero] at hι
  exact sub_eq_zero.mp hι.symm

/-- Canonical Weyl commutation relation `[∂_i, x_j] = δ_{ji}` in `LaurentWeylAlgebra R ι`. -/
@[simp, grind =] theorem weylPartial_mul_weylX_sub [DecidableEq ι] (i j : ι) :
    weylPartial (R := R) i * weylX j - weylX j * weylPartial i = if j = i then 1 else 0 := by
  rw [weylPartial, weylX, _root_.LieRinehartAlgebra.EnvelopingAlgebra.ιL_mul_ιA_sub,
    ← toralWittEquivDer_apply, toralWittEquivDer_inv_smul_basisVec, laurentPDeriv_coord]
  split_ifs <;> simp

/-- `LaurentWeylAlgebra R ι` is generated as an `R`-algebra by `x_i`, `x_i⁻¹`, and `∂_i`. -/
theorem adjoin_weylGenerators_eq_top [DecidableEq ι] :
    Algebra.adjoin R
      (Set.range (weylX (R := R) (ι := ι)) ∪ Set.range (weylXInv (R := R) (ι := ι)) ∪
        Set.range (weylPartial (R := R) (ι := ι))) = ⊤ := by
  let S := Algebra.adjoin R
    (Set.range (weylX (R := R) (ι := ι)) ∪ Set.range (weylXInv (R := R) (ι := ι)) ∪
      Set.range (weylPartial (R := R) (ι := ι)))
  have hA : ∀ a : LaurentPoly R ι,
      _root_.LieRinehartAlgebra.EnvelopingAlgebra.ιA R (LaurentPoly R ι) (ToralWitt R ι) a ∈ S := by
    have hle : Algebra.adjoin R
        (Set.range (laurentCoord (R := R) (ι := ι)) ∪
          Set.range (laurentCoordInv (R := R) (ι := ι))) ≤
        S.comap (_root_.LieRinehartAlgebra.EnvelopingAlgebra.ιA R
          (LaurentPoly R ι) (ToralWitt R ι)) := by
      rw [Algebra.adjoin_le_iff]
      rintro g (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, rfl⟩))
      · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))
    rw [adjoin_laurentCoord_inv_eq_top] at hle
    exact fun a ↦ hle (Algebra.mem_top (x := a))
  have hL : ∀ w : ToralWitt R ι,
      _root_.LieRinehartAlgebra.EnvelopingAlgebra.ιL R (LaurentPoly R ι) (ToralWitt R ι) w ∈ S := by
    intro w
    have hw : w = ∑ i : ι, (w.coeff i * laurentCoord (R := R) i) •
        (laurentCoordInv (R := R) i •
          GeneralizedWitt.basisVec (hcomm := toralDeriv_comm R ι) i) := by
      conv_lhs => rw [GeneralizedWitt.eq_sum_smul_basisVec w]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_smul, mul_assoc, laurentCoord_mul_inv, mul_one]
    rw [hw, map_sum]
    refine sum_mem fun i _ ↦ ?_
    rw [_root_.LieRinehartAlgebra.EnvelopingAlgebra.ιL_smul]
    exact mul_mem (hA _) (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))
  rw [eq_top_iff]
  intro u _
  exact _root_.LieRinehartAlgebra.EnvelopingAlgebra.induction hA hL
    (fun _ _ ↦ add_mem) (fun _ _ ↦ mul_mem) u

section WeylFunctors
attribute [local instance 100] LieRing.ofAssociativeRing
variable {P : Type w₂} [AddCommGroup P] [Module R P] [Module (LaurentPoly R ι) P]
  [IsScalarTower R (LaurentPoly R ι) P]

/-- Restrict an `A_ι`-extending representation `Φ : LaurentWeylAlgebra R ι →ₐ[R] Module.End R P`
to a full representation of `ToralWitt R ι` on `P`. -/
noncomputable def weylRepToWittRep (Φ : LaurentWeylAlgebra R ι →ₐ[R] Module.End R P)
    (hΦ : ∀ (a : LaurentPoly R ι) (p : P),
      Φ (_root_.LieRinehartAlgebra.EnvelopingAlgebra.ιA R (LaurentPoly R ι) (ToralWitt R ι) a) p =
        a • p) :
    WeakRep R (LaurentPoly R ι) (ToralWitt R ι) P :=
  (WeakRep.repEquivEnvelopingAlgHom.symm ⟨Φ, hΦ⟩).1

@[simp, grind =] theorem weylRepToWittRep_apply (Φ : LaurentWeylAlgebra R ι →ₐ[R] Module.End R P)
    (hΦ : ∀ (a : LaurentPoly R ι) (p : P),
      Φ (_root_.LieRinehartAlgebra.EnvelopingAlgebra.ιA R (LaurentPoly R ι) (ToralWitt R ι) a) p =
        a • p)
    (w : ToralWitt R ι) (p : P) :
    weylRepToWittRep Φ hΦ w p =
      Φ (_root_.LieRinehartAlgebra.EnvelopingAlgebra.ιL R (LaurentPoly R ι) (ToralWitt R ι) w) p :=
  WeakRep.repEquivEnvelopingAlgHom_symm_apply ⟨Φ, hΦ⟩ w p

/-- Every restricted Weyl representation `weylRepToWittRep Φ hΦ` is a full `A_ι`-linear
representation of `ToralWitt R ι`. -/
theorem isRep_weylRepToWittRep (Φ : LaurentWeylAlgebra R ι →ₐ[R] Module.End R P)
    (hΦ : ∀ (a : LaurentPoly R ι) (p : P),
      Φ (_root_.LieRinehartAlgebra.EnvelopingAlgebra.ιA R (LaurentPoly R ι) (ToralWitt R ι) a) p =
        a • p) :
    (weylRepToWittRep Φ hΦ).IsRep :=
  (WeakRep.repEquivEnvelopingAlgHom.symm ⟨Φ, hΦ⟩).2

/-- Functor `F_H^P : LieModCat R (Matrix ι ι R) ⥤ WRepCat R (LaurentPoly R ι) (ToralWitt R ι)`
sending `(V; θ) ↦ (V ⊗_R P; (ρ|_{𝒲_ι} ⊞ θ) ∘ ι_H)` for a `LaurentWeylAlgebra` representation `P`. -/
noncomputable def toralWittWeylFunctor [DecidableEq ι]
    (Φ : LaurentWeylAlgebra R ι →ₐ[R] Module.End R P)
    (hΦ : ∀ (a : LaurentPoly R ι) (p : P),
      Φ (_root_.LieRinehartAlgebra.EnvelopingAlgebra.ιA R (LaurentPoly R ι) (ToralWitt R ι) a) p =
        a • p) :
    LieModCat.{w₁} R (Matrix ι ι R) ⥤
      WRepCat.{max w₁ w₂} R (LaurentPoly R ι) (ToralWitt R ι) where
  obj V := WRepCat.of ((weylRepToWittRep Φ hΦ).shenLarsson (toralWittCrossedHom R ι) V)
  map ψ := WRepCat.ofHom
    (WeakRep.shenLarssonMap (toralWittCrossedHom R ι) ψ.hom (WeakRep.Hom.id _))
  map_id _ := WRepCat.rightBaseTensor_hom_ext fun _ _ ↦ rfl
  map_comp _ _ := WRepCat.rightBaseTensor_hom_ext fun _ _ ↦ rfl

@[simp, grind =] theorem toralWittWeylFunctor_obj [DecidableEq ι]
    (Φ : LaurentWeylAlgebra R ι →ₐ[R] Module.End R P)
    (hΦ : ∀ (a : LaurentPoly R ι) (p : P),
      Φ (_root_.LieRinehartAlgebra.EnvelopingAlgebra.ιA R (LaurentPoly R ι) (ToralWitt R ι) a) p =
        a • p)
    (V : LieModCat.{w₁} R (Matrix ι ι R)) :
    (toralWittWeylFunctor Φ hΦ).obj V =
      WRepCat.of ((weylRepToWittRep Φ hΦ).shenLarsson (toralWittCrossedHom R ι) V) := rfl

@[grind =] theorem toralWittWeylFunctor_map_tmul [DecidableEq ι]
    (Φ : LaurentWeylAlgebra R ι →ₐ[R] Module.End R P)
    (hΦ : ∀ (a : LaurentPoly R ι) (p : P),
      Φ (_root_.LieRinehartAlgebra.EnvelopingAlgebra.ιA R (LaurentPoly R ι) (ToralWitt R ι) a) p =
        a • p)
    {V V' : LieModCat.{w₁} R (Matrix ι ι R)} (ψ : V ⟶ V') (v : V) (p : P) :
    ((toralWittWeylFunctor Φ hΦ).map ψ).hom (RightBaseTensor.tmul v p) =
      RightBaseTensor.tmul (ψ.hom v) p := rfl
end WeylFunctors
end WeylAlgebra

/-! ### 2. `(p, q)`-crossed homomorphism `H_{p,q}` and twisting endofunctor `F_{p,q}` -/

section HPQTwisting
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Embed a univariate Laurent polynomial `f ∈ R[T; T⁻¹]` into `LaurentPoly R ι` along the `i`-th
coordinate `T ↦ x_i`, `T⁻¹ ↦ x_i⁻¹`. -/
noncomputable def evalLaurentCoord {R ι : Type*} [CommSemiring R] (i : ι) :
    LaurentPolynomial R →ₐ[R] LaurentPoly R ι :=
  TauCeti.laurentEval (laurentCoordUnit (R := R) i)

@[simp, grind =] theorem evalLaurentCoord_T {R ι : Type*} [CommSemiring R] (i : ι) (n : ℤ) :
    evalLaurentCoord (R := R) i (LaurentPolynomial.T n) =
      laurentMonomial (n • ⇑(Finsupp.single i (1 : ℤ))) := by
  rw [evalLaurentCoord, TauCeti.laurentEval_T, val_laurentCoordUnit_zpow]

@[simp, grind =] theorem evalLaurentCoord_C {R ι : Type*} [CommSemiring R] (i : ι) (c : R) :
    evalLaurentCoord (R := R) i (LaurentPolynomial.C c) = algebraMap R (LaurentPoly R ι) c :=
  AlgHom.apply_laurentPolynomial_C _ c

/-- For `j ≠ i`, the toral derivation `d_j` vanishes on `evalLaurentCoord i f`. -/
theorem toralDeriv_evalLaurentCoord_of_ne {R ι : Type*} [CommRing R] {i j : ι} (hji : j ≠ i)
    (f : LaurentPolynomial R) : toralDeriv j (evalLaurentCoord i f) = 0 := by
  classical
  refine AddMonoidAlgebra.induction_linear f (by simp)
    (fun f₁ f₂ ih₁ ih₂ ↦ by rw [map_add, map_add, ih₁, ih₂, add_zero]) fun n c ↦ ?_
  have hsingle : (AddMonoidAlgebra.single n c : LaurentPolynomial R) =
      c • LaurentPolynomial.T n := by
    change AddMonoidAlgebra.single n c = c • AddMonoidAlgebra.single n 1
    rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [hsingle, map_smul, evalLaurentCoord_T, Derivation.map_smul, toralDeriv_monomial]
  have h0 : (n • ⇑(Finsupp.single i (1 : ℤ))) j = 0 := by
    simp [Pi.smul_apply, hji.symm]
  simp [h0]

/-- Canonical abelian `LieAction` of any Lie–Rinehart algebra `(R, A, L)` on its commutative base
ring `A` (equipped with the zero commutator Lie bracket) via the anchor `x ↦ a ↦ ⁅x, a⁆`. -/
def baseAbelianLieAction (R A L : Type*) [CommRing R] [CommRing A] [Algebra R A]
    [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
    [_root_.LieRinehartRing A L] [_root_.LieRinehartAlgebra R A L] :
    LieAction R A L A where
  toFun x :=
    { __ := LieModule.toEnd R L A x
      leibniz' := fun {a b} ↦ by
        have h1 : ⁅a, b⁆ = 0 := by rw [Ring.lie_def, mul_comm, sub_self]
        have h2 : ⁅a, ⁅x, b⁆⁆ = 0 := by rw [Ring.lie_def, mul_comm, sub_self]
        have h3 : ⁅b, ⁅x, a⁆⁆ = 0 := by rw [Ring.lie_def, mul_comm, sub_self]
        change ⁅x, ⁅a, b⁆⁆ = ⁅a, ⁅x, b⁆⁆ - ⁅b, ⁅x, a⁆⁆
        rw [h1, h2, h3, lie_zero, sub_zero] }
  map_add' x y := LieDerivation.ext fun a ↦ add_lie x y a
  map_smul' c x := LieDerivation.ext fun a ↦ smul_lie c x a
  map_lie' {x y} := LieDerivation.ext fun a ↦ lie_lie x y a
  map_smul_left' a x b := _root_.LieRinehartRing.lie_smul_eq_mul a b x
  leibniz_smul' x a b := _root_.LieRinehartRing.leibniz_mul_right x a b

@[simp, grind =] theorem baseAbelianLieAction_apply {R A L : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
    [_root_.LieRinehartRing A L] [_root_.LieRinehartAlgebra R A L] (x : L) (a : A) :
    baseAbelianLieAction R A L x a = ⁅x, a⁆ := rfl

section HPQMaps
variable {R : Type r} {ι : Type v} [CommRing R] [Fintype ι]

/-- `(p, q)`-linear map `H_{p,q} : ToralWitt R ι →ₗ[R] LaurentPoly R ι` sending
`w ↦ ∑ i, p_i(x_i) * w.coeff i + q • divMap w`. -/
noncomputable def hpqLinear (p : ι → LaurentPolynomial R) (q : R) :
    ToralWitt R ι →ₗ[R] LaurentPoly R ι :=
  { toFun := fun w ↦ ∑ i : ι, evalLaurentCoord i (p i) * w.coeff i
    map_add' := fun w z ↦ by simp only [GeneralizedWitt.coeff_add, mul_add, Finset.sum_add_distrib]
    map_smul' := fun c w ↦ by
      simp only [GeneralizedWitt.coeff_smul_R, mul_smul_comm, Finset.smul_sum, RingHom.id_apply] } +
    q • GeneralizedWitt.divMap (toralDeriv_comm R ι)

@[simp, grind =] theorem hpqLinear_apply (p : ι → LaurentPolynomial R) (q : R)
    (w : ToralWitt R ι) :
    hpqLinear p q w =
      (∑ i : ι, evalLaurentCoord i (p i) * w.coeff i) +
        q • GeneralizedWitt.divMap (toralDeriv_comm R ι) w := rfl

/-- Monomial formula `H_{p,q}(x^r d_i) = (p_i(x_i) + q * r_i) * x^r`. -/
@[grind =] theorem hpqLinear_gen [DecidableEq ι] (p : ι → LaurentPolynomial R) (q : R)
    (r : ι → ℤ) (i : ι) :
    hpqLinear p q (toralWittGen r i) =
      (evalLaurentCoord i (p i) + algebraMap R (LaurentPoly R ι) (q * r i)) *
        laurentMonomial r := by
  rw [hpqLinear_apply, toralWittGen_def, GeneralizedWitt.divMap_smul_basisVec, toralDeriv_monomial,
    Finset.sum_eq_single i]
  · simp [map_mul, Algebra.smul_def, add_mul, mul_assoc]
  · intro k _ hki; simp [hki]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- `H_{p,q}` is an `R`-Lie derivation `LieDerivation R (ToralWitt R ι) (LaurentPoly R ι)` into
the anchor `ToralWitt R ι`-module `LaurentPoly R ι`. -/
noncomputable def hpqDerivation (p : ι → LaurentPolynomial R) (q : R) :
    LieDerivation R (ToralWitt R ι) (LaurentPoly R ι) where
  __ := hpqLinear p q
  leibniz' {w z} := by
    change hpqLinear p q ⁅w, z⁆ = ⁅w, hpqLinear p q z⁆ - ⁅z, hpqLinear p q w⁆
    simp only [hpqLinear_apply, GeneralizedWitt.divMap_lie, lie_add, lie_smul, smul_sub]
    have hp : (∑ k : ι, evalLaurentCoord k (p k) * ⁅w, z⁆.coeff k) =
        ⁅w, ∑ k : ι, evalLaurentCoord k (p k) * z.coeff k⁆ -
          ⁅z, ∑ k : ι, evalLaurentCoord k (p k) * w.coeff k⁆ := by
      simp only [GeneralizedWitt.coeff_lie, GeneralizedWitt.lie_base_apply, map_sum,
        Derivation.leibniz, smul_eq_mul, Finset.mul_sum, mul_add, mul_sub,
        Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hextra (u v : ToralWitt R ι) :
          ∑ j : ι, ∑ k : ι, u.coeff j * (v.coeff k * toralDeriv j (evalLaurentCoord k (p k))) =
            ∑ k : ι, u.coeff k * v.coeff k * toralDeriv k (evalLaurentCoord k (p k)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_eq_single j]
        · ring
        · intro k _ hkj
          rw [toralDeriv_evalLaurentCoord_of_ne (Ne.symm hkj), mul_zero, mul_zero]
        · intro hj; exact (hj (Finset.mem_univ j)).elim
      have hcomm_diag :
          (∑ k : ι, w.coeff k * z.coeff k * toralDeriv k (evalLaurentCoord k (p k))) =
            ∑ k : ι, z.coeff k * w.coeff k * toralDeriv k (evalLaurentCoord k (p k)) :=
        Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hextra w z, hextra z w, hcomm_diag,
        Finset.sum_comm (f := fun k j ↦
          evalLaurentCoord k (p k) * (w.coeff j * toralDeriv j (z.coeff k))),
        Finset.sum_comm (f := fun k j ↦
          evalLaurentCoord k (p k) * (z.coeff j * toralDeriv j (w.coeff k)))]
      have hterm (u v : ToralWitt R ι) :
          (∑ j : ι, ∑ k : ι, evalLaurentCoord k (p k) * (u.coeff j * toralDeriv j (v.coeff k))) =
            ∑ j : ι, ∑ k : ι, u.coeff j * (evalLaurentCoord k (p k) * toralDeriv j (v.coeff k)) :=
        Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hterm w z, hterm z w]; ring
    rw [hp]; abel

@[simp, grind =] theorem hpqDerivation_apply (p : ι → LaurentPolynomial R) (q : R)
    (w : ToralWitt R ι) : hpqDerivation p q w = hpqLinear p q w := rfl

/-- Crossed homomorphism `H_{p,q} : ToralWitt R ι → LaurentPoly R ι ⊗[R] R` into the `1`-dimensional
abelian Lie algebra `R` extended by `LaurentPoly R ι`. -/
noncomputable def hpqCrossedHom (p : ι → LaurentPolynomial R) (q : R) :
    _root_.LieAlgebra.CrossedHom
      (scalarLieAction R (LaurentPoly R ι) (ToralWitt R ι) R).toLieHom where
  toLinearMap := (TensorProduct.rid R (LaurentPoly R ι)).symm.toLinearMap.comp (hpqLinear p q)
  map_lie_crossed' w z := by
    change hpqDerivation p q ⁅w, z⁆ ⊗ₜ[R] (1 : R) =
      scalarLieAction R (LaurentPoly R ι) (ToralWitt R ι) R w (hpqLinear p q z ⊗ₜ[R] (1 : R)) -
        scalarLieAction R (LaurentPoly R ι) (ToralWitt R ι) R z (hpqLinear p q w ⊗ₜ[R] (1 : R)) +
        ⁅hpqLinear p q w ⊗ₜ[R] (1 : R), hpqLinear p q z ⊗ₜ[R] (1 : R)⁆
    have h0 : ⁅(1 : R), (1 : R)⁆ = 0 := by rw [Ring.lie_def, sub_self]
    rw [LieDerivation.apply_lie_eq_sub, scalarLieAction_tmul, scalarLieAction_tmul,
      _root_.LieAlgebra.ExtendScalars.bracket_tmul, h0, TensorProduct.tmul_zero, add_zero,
      TensorProduct.sub_tmul, hpqDerivation_apply, hpqDerivation_apply]

@[simp, grind =] theorem hpqCrossedHom_apply (p : ι → LaurentPolynomial R) (q : R)
    (w : ToralWitt R ι) : hpqCrossedHom p q w = hpqLinear p q w ⊗ₜ[R] (1 : R) := rfl

/-- `H_{p,q}` viewed as a crossed homomorphism into `LaurentPoly R ι` under
`baseAbelianLieAction`. -/
noncomputable def hpqBaseCrossedHom (p : ι → LaurentPolynomial R) (q : R) :
    _root_.LieAlgebra.CrossedHom
      (baseAbelianLieAction R (LaurentPoly R ι) (ToralWitt R ι)).toLieHom where
  toLinearMap := hpqLinear p q
  map_lie_crossed' w z := by
    have h0 : ⁅hpqLinear p q w, hpqLinear p q z⁆ = 0 := by rw [Ring.lie_def, mul_comm, sub_self]
    change hpqDerivation p q ⁅w, z⁆ =
      ⁅w, hpqLinear p q z⁆ - ⁅z, hpqLinear p q w⁆ + ⁅hpqLinear p q w, hpqLinear p q z⁆
    rw [h0, add_zero, LieDerivation.apply_lie_eq_sub, hpqDerivation_apply, hpqDerivation_apply]

@[simp, grind =] theorem hpqBaseCrossedHom_apply (p : ι → LaurentPolynomial R) (q : R)
    (w : ToralWitt R ι) : hpqBaseCrossedHom p q w = hpqLinear p q w := rfl

/-- Graph weak homomorphism `ι_{H_{p,q}} : 𝒲_ι → 𝒲_ι ⋊_{Id} A_ι` sending
`w ↦ ⟨w, hpqLinear p q w⟩`. -/
noncomputable def hpqSemiDirectWeakHom (p : ι → LaurentPolynomial R) (q : R) :
    WeakHom R (LaurentPoly R ι) (ToralWitt R ι)
      (SemiDirect (baseAbelianLieAction R (LaurentPoly R ι) (ToralWitt R ι))) :=
  graphWeakHom (baseAbelianLieAction R (LaurentPoly R ι) (ToralWitt R ι)) (hpqBaseCrossedHom p q)

@[simp, grind =] theorem hpqSemiDirectWeakHom_apply (p : ι → LaurentPolynomial R) (q : R)
    (w : ToralWitt R ι) :
    hpqSemiDirectWeakHom p q w = ⟨w, hpqLinear p q w⟩ :=
  graphWeakHom_apply _ _ w
end HPQMaps

/-- Extend any weak representation `ρ : WeakRep R A L M` to `SemiDirect (baseAbelianLieAction)` via
`⟨x, a⟩ m ↦ ρ x m + a • m`. -/
def LieRinehartAlgebra.WeakRep.extendBaseAbelian {R A L M : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
    [_root_.LieRinehartRing A L] [_root_.LieRinehartAlgebra R A L]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (ρ : WeakRep R A L M) :
    WeakRep R A (SemiDirect (baseAbelianLieAction R A L)) M :=
  WeakRep.ofLinearEnd
    { toFun := fun z ↦ (ρ z.fst).toLinearMap + Algebra.lsmul R R M z.snd
      map_add' := fun z₁ z₂ ↦ LinearMap.ext fun m ↦ by simp; abel
      map_smul' := fun c z ↦ LinearMap.ext fun m ↦ by simp [smul_add] }
    (fun z₁ z₂ m ↦ by
      have hcomm : ⁅z₁.snd, z₂.snd⁆ = 0 := by rw [Ring.lie_def, mul_comm, sub_self]
      have hmul : z₁.snd • (z₂.snd • m) = z₂.snd • (z₁.snd • m) := by
        rw [← mul_smul, mul_comm, mul_smul]
      change ρ ⁅z₁, z₂⁆.fst m + ⁅z₁, z₂⁆.snd • m =
        (ρ z₁.fst (ρ z₂.fst m + z₂.snd • m) + z₁.snd • (ρ z₂.fst m + z₂.snd • m)) -
          (ρ z₂.fst (ρ z₁.fst m + z₁.snd • m) + z₂.snd • (ρ z₁.fst m + z₁.snd • m))
      simp only [SemiDirect.lie_eq_mk, baseAbelianLieAction_apply, hcomm, add_zero]
      rw [ρ.map_lie_apply, _root_.AtiyahDerivation.map_add (ρ z₁.fst),
        _root_.AtiyahDerivation.map_add (ρ z₂.fst), ρ.leibniz, ρ.leibniz,
        smul_add, smul_add, hmul, sub_smul]
      abel)
    (fun z b m ↦ by
      have hmul : z.snd • (b • m) = b • (z.snd • m) := by rw [← mul_smul, mul_comm, mul_smul]
      change ρ z.fst (b • m) + z.snd • (b • m) = b • (ρ z.fst m + z.snd • m) + ⁅z, b⁆ • m
      rw [SemiDirect.lie_base_apply, ρ.leibniz, hmul, smul_add]
      abel)

@[simp, grind =] theorem LieRinehartAlgebra.WeakRep.extendBaseAbelian_apply {R A L M : Type*}
    [CommRing R] [CommRing A] [Algebra R A] [LieRing L] [LieAlgebra R L] [Module A L]
    [LieRingModule L A] [_root_.LieRinehartRing A L] [_root_.LieRinehartAlgebra R A L]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (ρ : WeakRep R A L M) (z : SemiDirect (baseAbelianLieAction R A L)) (m : M) :
    ρ.extendBaseAbelian z m = ρ z.fst m + z.snd • m := rfl

/-- `(p, q)`-twisted weak representation `ρ ∘ ι_{H_{p,q}}` on `M` sending
`w m ↦ ρ w m + hpqLinear p q w • m`. -/
noncomputable def LieRinehartAlgebra.WeakRep.twistHPQ {R ι M : Type*} [CommRing R] [Fintype ι]
    [AddCommGroup M] [Module R M] [Module (LaurentPoly R ι) M]
    [IsScalarTower R (LaurentPoly R ι) M]
    (p : ι → LaurentPolynomial R) (q : R)
    (ρ : WeakRep R (LaurentPoly R ι) (ToralWitt R ι) M) :
    WeakRep R (LaurentPoly R ι) (ToralWitt R ι) M :=
  ρ.extendBaseAbelian.compWeakHom (hpqSemiDirectWeakHom p q)

@[simp, grind =] theorem LieRinehartAlgebra.WeakRep.twistHPQ_apply {R ι M : Type*} [CommRing R]
    [Fintype ι] [AddCommGroup M] [Module R M] [Module (LaurentPoly R ι) M]
    [IsScalarTower R (LaurentPoly R ι) M]
    (p : ι → LaurentPolynomial R) (q : R)
    (ρ : WeakRep R (LaurentPoly R ι) (ToralWitt R ι) M) (w : ToralWitt R ι) (m : M) :
    ρ.twistHPQ p q w m = ρ w m + hpqLinear p q w • m := by
  simp [twistHPQ]

section HPQFunctor
variable {R : Type r} {ι : Type v} [CommRing R] [Fintype ι]
  (p : ι → LaurentPolynomial R) (q : R)

/-- Twisting endofunctor `F_{p,q} : WRepCat.{w} R (LaurentPoly R ι) (ToralWitt R ι) ⥤
WRepCat.{w} R (LaurentPoly R ι) (ToralWitt R ι)` sending `(M; ρ) ↦ (M; ρ ∘ ι_{H_{p,q}})`. -/
noncomputable def toralWittFunctorPQ :
    WRepCat.{w} R (LaurentPoly R ι) (ToralWitt R ι) ⥤
      WRepCat.{w} R (LaurentPoly R ι) (ToralWitt R ι) where
  obj M := WRepCat.of (M.rep.twistHPQ p q)
  map φ := WRepCat.mkHom φ.hom.toLinearMap fun w m ↦ by
    simp [φ.hom.map_rep w m, map_smul]
  map_id _ := WRepCat.hom_ext_apply fun _ ↦ rfl
  map_comp _ _ := WRepCat.hom_ext_apply fun _ ↦ rfl

@[simp, grind =] theorem toralWittFunctorPQ_obj
    (M : WRepCat.{w} R (LaurentPoly R ι) (ToralWitt R ι)) :
    (toralWittFunctorPQ.{r, v, w} p q).obj M = WRepCat.of (M.rep.twistHPQ p q) := rfl

/-- Morphism action of `toralWittFunctorPQ p q` is the identity on underlying maps. -/
@[grind =] theorem toralWittFunctorPQ_map_apply
    {M M' : WRepCat.{w} R (LaurentPoly R ι) (ToralWitt R ι)} (φ : M ⟶ M') (m : M) :
    ((toralWittFunctorPQ.{r, v, w} p q).map φ).hom m = φ.hom m := rfl

/-- Equivariant `A_ι`-linear equivalence identifying the Shen–Larsson twist of `ρ` by
`ScalarWeightModule R` along `hpqCrossedHom p q` with `ρ.twistHPQ p q` on `M` itself. -/
noncomputable def shenLarssonHPQEquiv {M : Type w} [AddCommGroup M] [Module R M]
    [Module (LaurentPoly R ι) M] [IsScalarTower R (LaurentPoly R ι) M]
    (ρ : WeakRep R (LaurentPoly R ι) (ToralWitt R ι) M) :
    WeakRep.Equiv (ρ.shenLarsson (hpqCrossedHom p q) (ScalarWeightModule R)) (ρ.twistHPQ p q) where
  toLinearEquiv :=
    (RightBaseTensor.toSwapEquivA.trans
      (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl (LaurentPoly R ι) M)
        (ScalarWeightModule.linearEquiv R))).trans
      (TensorProduct.AlgebraTensorModule.rid R (LaurentPoly R ι) M)
  map_rep' w t := by
    let e : RightBaseTensor R (LaurentPoly R ι) (ScalarWeightModule R) M ≃ₗ[LaurentPoly R ι] M :=
      (RightBaseTensor.toSwapEquivA.trans
        (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl (LaurentPoly R ι) M)
          (ScalarWeightModule.linearEquiv R))).trans
        (TensorProduct.AlgebraTensorModule.rid R (LaurentPoly R ι) M)
    have hetmul (v : ScalarWeightModule R) (m : M) : e (RightBaseTensor.tmul v m) = v.val • m := rfl
    change e (ρ.shenLarsson (hpqCrossedHom p q) (ScalarWeightModule R) w t) =
      ρ.twistHPQ p q w (e t)
    induction t using RightBaseTensor.induction_on with
    | tmul_mem v m =>
      have hv : (⁅(1 : R), v⁆ : ScalarWeightModule R) = v := by ext; simp
      have hsmul : ρ w (v.val • m) = v.val • ρ w m := (ρ w).toLinearMap.map_smul v.val m
      rw [WeakRep.shenLarsson_tmul, hpqCrossedHom_apply, WeakRep.boxplusFiber_tmul_tmul, hv,
        map_add, hetmul, hetmul, WeakRep.twistHPQ_apply, hetmul, hsmul,
        smul_comm v.val (hpqLinear p q w) m]
    | add _ _ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂, map_add, map_add]

@[simp, grind =] theorem shenLarssonHPQEquiv_tmul {M : Type w} [AddCommGroup M] [Module R M]
    [Module (LaurentPoly R ι) M] [IsScalarTower R (LaurentPoly R ι) M]
    (ρ : WeakRep R (LaurentPoly R ι) (ToralWitt R ι) M) (v : ScalarWeightModule R) (m : M) :
    shenLarssonHPQEquiv p q ρ (RightBaseTensor.tmul v m) = v.val • m := rfl

/-- Natural isomorphism identifying `shenLarssonTwistingFunctor (hpqCrossedHom p q)
(ScalarWeightModule.obj R)` with `toralWittFunctorPQ p q`. -/
noncomputable def toralWittFunctorPQIso :
    LieRinehartAlgebra.shenLarssonTwistingFunctor
      (hpqCrossedHom p q) (ScalarWeightModule.obj R) ≅
      toralWittFunctorPQ.{r, v, max r w} p q :=
  NatIso.ofComponents
    (fun M ↦ WRepCat.mkIso (shenLarssonHPQEquiv p q M.rep))
    (fun {_ _} φ ↦ WRepCat.rightBaseTensor_hom_ext fun v m ↦
      (φ.hom.toLinearMap.map_smul_of_tower v.val m).symm)

/-- Over `[Nontrivial R]` and `[Nonempty ι]`, `hpqCrossedHom 0 1` is nonzero. -/
theorem hpqCrossedHom_zero_one_ne_zero [Nontrivial R] [Nonempty ι] :
    hpqCrossedHom (R := R) (ι := ι) 0 1 ≠ 0 := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  intro h0
  let w := toralWittGen (R := R) (Pi.single i₀ 1) i₀
  have h1 := congrArg (TensorProduct.rid R (LaurentPoly R ι))
    (congrArg (fun H : _root_.LieAlgebra.CrossedHom _ ↦ H w) h0)
  simp only [hpqCrossedHom_apply, TensorProduct.rid_tmul, one_smul,
    _root_.LieAlgebra.CrossedHom.zero_apply, map_zero, w, hpqLinear_gen, Pi.zero_apply, map_zero,
    zero_add, Pi.single_eq_same, Int.cast_one, mul_one, map_one, one_mul] at h1
  exact laurentMonomial_ne_zero _ h1
end HPQFunctor
end HPQTwisting

end Papers.arxiv_1908_02549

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

public import Papers.arxiv_1908_02549.GeneralizedWitt
public import Papers.arxiv_1908_02549.LeibnizShenLarsson
public import TauCeti.Algebra.Lie.Symplectic.Basic

/-!
# Generalized Special and Hamiltonian Cartan-Type Lie Algebras and Shen–Larsson Functors

This module formalizes the divergence-free (`𝒮_n(A, Δ)`) and Hamiltonian (`ℋ_n(A, Δ)`) parts of
Section 4.4 of Y. Pei, Y. Sheng, R. Tang, and K. Zhao, *Actions of monoidal categories and
representations of Cartan type Lie algebras* (`arXiv:1908.02549v3`, ll. 1355–1403), over arbitrary
commutative rings `R` and `A` (`[Algebra R A]`) and any finite index type `ι`
(`[Fintype ι] [DecidableEq ι]`):

1. **Generalized special (divergence-free) algebra `GeneralizedSpecial`**: the divergence
   `1`-cocycle `GeneralizedWitt.divMap` cuts out `GeneralizedSpecial hcomm` with Leibniz pair
   anchor `GeneralizedSpecial.anchor`. A characteristic-free split retraction
   `Matrix ι ι R →ₗ[R] LieAlgebra.SpecialLinear.sl ι R` yields `GeneralizedSpecial.crossedHom`
   and the induced Shen–Larsson functors (Cor. 4.17).
2. **Generalized Hamiltonian algebra `GeneralizedHamiltonian`**: for commuting derivations
   `D : ι ⊕ ι → Derivation R A A`, `GeneralizedWitt.hamiltonianMap` satisfies
   `⁅hamiltonianMap a, hamiltonianMap b⁆ = hamiltonianMap (poissonBracket D a b)`, cutting out
   `GeneralizedHamiltonian hcomm` with anchor `GeneralizedHamiltonian.anchor`. A
   characteristic-free block retraction `Matrix (ι ⊕ ι) (ι ⊕ ι) R →ₗ[R] sp ι R` yields
   `GeneralizedHamiltonian.crossedHom` and the induced Shen–Larsson functors (Cor. 4.18).
3. **`[Nontrivial R]` polynomial witnesses**: on `MvPolynomial (Fin 2) R` and
   `MvPolynomial (Fin 1 ⊕ Fin 1) R` with `MvPolynomial.pderiv`, both restricted crossed
   homomorphisms are nonzero, `GeneralizedHamiltonian` is nontrivial, and neither
   `GeneralizedSpecial` nor `GeneralizedHamiltonian` is closed under `A`-scalar multiplication.

All declarations in this module are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1908_02549.LieRinehartAlgebra.GeneralizedSpecial`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.GeneralizedSpecial.anchor`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.GeneralizedSpecial.crossedHom`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.GeneralizedSpecial.extendScalars_incl_crossedHom`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.GeneralizedSpecial.shenLarssonBifunctor`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.GeneralizedSpecial.shenLarssonTwistingFunctor`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.GeneralizedSpecial.shenLarssonNaturalFunctor`
- `Papers.arxiv_1908_02549.LieRinehartAlgebra.GeneralizedWitt.poissonBracket`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.GeneralizedWitt.hamiltonianMap`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.GeneralizedWitt.lie_hamiltonianMap`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.GeneralizedHamiltonian`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.GeneralizedHamiltonian.anchor`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.GeneralizedHamiltonian.crossedHom`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.GeneralizedHamiltonian.shenLarssonBifunctor`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.GeneralizedHamiltonian.shenLarssonTwistingFunctor`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.GeneralizedHamiltonian.shenLarssonNaturalFunctor`
- `Papers.arxiv_1908_02549.LieRinehartAlgebra.GeneralizedSpecial.mvPoly_not_closed_under_smul`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.GeneralizedSpecial.mvPoly_crossedHom_ne_zero`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.GeneralizedHamiltonian.mvPoly_ne_bot`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.GeneralizedHamiltonian.mvPoly_crossedHom_ne_zero`

## Source correspondence

- Generalized divergence-free algebra `𝒮_n(A, Δ)` and Corollary 4.17 (`\label{cor:gs}`,
  ll. 1355–1377): `GeneralizedSpecial`, `GeneralizedSpecial.anchor`,
  `GeneralizedSpecial.crossedHom`, `GeneralizedSpecial.extendScalars_incl_crossedHom`,
  `GeneralizedSpecial.shenLarssonNaturalFunctor`, `GeneralizedSpecial.shenLarssonBifunctor`,
  `GeneralizedSpecial.shenLarssonTwistingFunctor`,
  `GeneralizedSpecial.mvPoly_not_closed_under_smul`,
  `GeneralizedSpecial.mvPoly_crossedHom_ne_zero`.
- Generalized Hamiltonian algebra `ℋ_n(A, Δ)` and Corollary 4.18 (`\label{cor:gh}`,
  ll. 1379–1403): `GeneralizedWitt.poissonBracket`, `GeneralizedWitt.hamiltonianMap`,
  `GeneralizedWitt.lie_hamiltonianMap`, `GeneralizedHamiltonian`, `GeneralizedHamiltonian.anchor`,
  `GeneralizedHamiltonian.crossedHom`, `GeneralizedHamiltonian.extendScalars_incl_crossedHom`,
  `GeneralizedHamiltonian.shenLarssonNaturalFunctor`, `GeneralizedHamiltonian.shenLarssonBifunctor`,
  `GeneralizedHamiltonian.shenLarssonTwistingFunctor`, `GeneralizedHamiltonian.mvPoly_ne_bot`,
  `GeneralizedHamiltonian.mvPoly_not_closed_under_smul`,
  `GeneralizedHamiltonian.mvPoly_crossedHom_ne_zero`.
-/

@[expose] public section

namespace Papers.arxiv_1908_02549

universe r u v w w₁ w₂

open CategoryTheory
open _root_.LieRinehartRing _root_.LieRinehartAlgebra _root_.LieAlgebra
open scoped TensorProduct _root_.LieRinehartAlgebra

namespace LieRinehartAlgebra

/-! ### 1. Generalized special (divergence-free) Lie subalgebra `GeneralizedSpecial` -/

section SpecialAlgebra
variable {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A] [Fintype ι]
  {D : ι → Derivation R A A} (hcomm : ∀ i j, ⁅D i, D j⁆ = 0)

/-- Generalized divergence-free (special) Cartan-type Lie subalgebra
`𝒮_ι(A, D) = { w ∈ GeneralizedWitt hcomm | divMap hcomm w = 0 }`. -/
def GeneralizedSpecial : LieSubalgebra R (GeneralizedWitt hcomm) where
  __ := LinearMap.ker (GeneralizedWitt.divMap hcomm)
  lie_mem' {w z} hw hz := by
    change GeneralizedWitt.divMap hcomm ⁅w, z⁆ = 0
    have hw' : GeneralizedWitt.divMap hcomm w = 0 := hw
    have hz' : GeneralizedWitt.divMap hcomm z = 0 := hz
    rw [GeneralizedWitt.divMap_lie, hw', hz', lie_zero, lie_zero, sub_self]

namespace GeneralizedSpecial

@[simp, grind =] theorem mem_iff (w : GeneralizedWitt hcomm) :
    w ∈ GeneralizedSpecial hcomm ↔ GeneralizedWitt.divMap hcomm w = 0 := Iff.rfl

/-- Leibniz-pair anchor `GeneralizedSpecial hcomm →ₗ⁅R⁆ Derivation R A A` obtained by restricting
the Lie–Rinehart anchor of `GeneralizedWitt hcomm`. -/
def anchor : GeneralizedSpecial hcomm →ₗ⁅R⁆ Derivation R A A :=
  (_root_.LieRinehartAlgebra.anchor R A (GeneralizedWitt hcomm)).toLieHom.comp
    (GeneralizedSpecial hcomm).incl
@[simp, grind =] theorem anchor_apply (w : GeneralizedSpecial hcomm) (a : A) :
    anchor hcomm w a = ⁅w.1, a⁆ := rfl

section CrossedHom
attribute [local instance 100] LieRing.ofAssociativeRing
variable [DecidableEq ι]

private def slRetract (i₀ : ι) : Matrix ι ι R →ₗ[R] _root_.LieAlgebra.SpecialLinear.sl ι R where
  toFun M := ⟨M - M.trace • Matrix.single i₀ i₀ (1 : R), by
    change Matrix.trace (M - M.trace • Matrix.single i₀ i₀ (1 : R)) = 0
    simp [Matrix.trace_sub, Matrix.trace_single_eq_same]⟩
  map_add' M N := Subtype.ext <| by simp [Matrix.trace_add, add_smul]; abel
  map_smul' c M := Subtype.ext <| by simp [Matrix.trace_smul, smul_sub]

private lemma slRetract_incl (i₀ : ι) (X : _root_.LieAlgebra.SpecialLinear.sl ι R) :
    slRetract i₀ (X : Matrix ι ι R) = X := by
  ext a b; have htr : (X : Matrix ι ι R).trace = 0 := X.2; simp [slRetract, htr]

/-- The base-change Lie homomorphism `A ⊗[R] sl ι R →ₗ⁅R⁆ A ⊗[R] Matrix ι ι R` is injective over
every commutative ring `R`. -/
theorem extendScalars_sl_incl_injective :
    Function.Injective
      (_root_.LieAlgebra.ExtendScalars.map (AlgHom.id R A)
        (_root_.LieAlgebra.SpecialLinear.sl ι R).incl) := by
  by_cases hne : Nonempty ι
  · obtain ⟨i₀⟩ := hne
    let ret : A ⊗[R] Matrix ι ι R →ₗ[R] A ⊗[R] _root_.LieAlgebra.SpecialLinear.sl ι R :=
      TensorProduct.map (LinearMap.id : A →ₗ[R] A) (slRetract i₀)
    have hcomp : ret.comp
        (_root_.LieAlgebra.ExtendScalars.map (AlgHom.id R A)
          (_root_.LieAlgebra.SpecialLinear.sl ι R).incl).toLinearMap = LinearMap.id :=
      TensorProduct.ext' fun a X ↦ by
        change a ⊗ₜ[R] slRetract i₀ (X : Matrix ι ι R) = a ⊗ₜ[R] X; rw [slRetract_incl]
    exact Function.LeftInverse.injective fun z ↦ LinearMap.congr_fun hcomp z
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    have : Subsingleton (_root_.LieAlgebra.SpecialLinear.sl ι R) :=
      ⟨fun X Y ↦ Subtype.ext <| Matrix.ext fun i _ ↦ isEmptyElim i⟩
    have : Subsingleton (A ⊗[R] _root_.LieAlgebra.SpecialLinear.sl ι R) :=
      ⟨fun x y ↦ by
        have h0 (z : A ⊗[R] _root_.LieAlgebra.SpecialLinear.sl ι R) : z = 0 :=
          z.inductionOn (fun a X ↦ by rw [Subsingleton.elim X 0, TensorProduct.tmul_zero])
            (fun _ _ h₁ h₂ ↦ by rw [h₁, h₂, add_zero])
        rw [h0 x, h0 y]⟩
    exact Function.injective_of_subsingleton _

/-- Explicit `R`-linear lift `GeneralizedSpecial hcomm →ₗ[R] A ⊗[R] sl ι R` of the restricted
Witt crossed homomorphism. -/
noncomputable def crossedHomLinear :
    GeneralizedSpecial hcomm →ₗ[R] A ⊗[R] _root_.LieAlgebra.SpecialLinear.sl ι R :=
  if hne : 0 < Fintype.card ι then
    let i₀ : ι := Classical.choice (Fintype.card_pos_iff.mp hne)
    { toFun := fun w ↦
        (∑ i : ι, ∑ j : ι, if hij : i = j then 0 else
            D i (w.1.coeff j) ⊗ₜ[R] _root_.LieAlgebra.SpecialLinear.single i j hij (1 : R)) +
          ∑ i : ι, D i (w.1.coeff i) ⊗ₜ[R]
            _root_.LieAlgebra.SpecialLinear.singleSubSingle i i₀ (1 : R)
      map_add' := fun w z ↦ by
        have hcoe : (w + z).1 = w.1 + z.1 := rfl
        simp only [hcoe, GeneralizedWitt.coeff_add, map_add, TensorProduct.add_tmul,
          Finset.sum_add_distrib]
        have h1 (i : ι) :
            ∑ j : ι, (if hij : i = j then
                (0 : A ⊗[R] _root_.LieAlgebra.SpecialLinear.sl ι R) else
                D i (w.1.coeff j) ⊗ₜ[R] _root_.LieAlgebra.SpecialLinear.single i j hij (1 : R) +
                D i (z.1.coeff j) ⊗ₜ[R] _root_.LieAlgebra.SpecialLinear.single i j hij (1 : R)) =
              (∑ j : ι, if hij : i = j then 0 else
                D i (w.1.coeff j) ⊗ₜ[R] _root_.LieAlgebra.SpecialLinear.single i j hij (1 : R)) +
              (∑ j : ι, if hij : i = j then 0 else
                D i (z.1.coeff j) ⊗ₜ[R]
                  _root_.LieAlgebra.SpecialLinear.single i j hij (1 : R)) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
        simp_rw [h1, Finset.sum_add_distrib]; abel
      map_smul' := fun c w ↦ by
        have hcoe : (c • w).1 = c • w.1 := rfl
        simp only [hcoe, GeneralizedWitt.coeff_smul_R, Derivation.map_smul,
          TensorProduct.smul_tmul', RingHom.id_apply, smul_add, Finset.smul_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          split_ifs
          · simp
          · rfl }
  else 0

private lemma extendScalars_incl_crossedHomLinear (w : GeneralizedSpecial hcomm) :
    _root_.LieAlgebra.ExtendScalars.map (AlgHom.id R A)
        (_root_.LieAlgebra.SpecialLinear.sl ι R).incl
        (crossedHomLinear hcomm w) =
      GeneralizedWitt.crossedHom hcomm w.1 := by
  by_cases hne : 0 < Fintype.card ι
  · let i₀ : ι := Classical.choice (Fintype.card_pos_iff.mp hne)
    have hdef : crossedHomLinear hcomm w =
        (∑ i : ι, ∑ j : ι, if hij : i = j then 0 else
            D i (w.1.coeff j) ⊗ₜ[R] _root_.LieAlgebra.SpecialLinear.single i j hij (1 : R)) +
          ∑ i : ι, D i (w.1.coeff i) ⊗ₜ[R]
            _root_.LieAlgebra.SpecialLinear.singleSubSingle i i₀ (1 : R) :=
      by simp only [crossedHomLinear, dite_eq_left, hne, LinearMap.coe_mk, AddHom.coe_mk, i₀]
    rw [hdef, map_add, map_sum, map_sum, GeneralizedWitt.crossedHom_apply]
    have hdiag :
        ∑ i : ι, (_root_.LieAlgebra.ExtendScalars.map (AlgHom.id R A)
            (_root_.LieAlgebra.SpecialLinear.sl ι R).incl)
            (D i (w.1.coeff i) ⊗ₜ[R]
              _root_.LieAlgebra.SpecialLinear.singleSubSingle i i₀ (1 : R)) =
          ∑ i : ι, D i (w.1.coeff i) ⊗ₜ[R] Matrix.single i i (1 : R) := by
      have hsub (i : ι) :
          (_root_.LieAlgebra.ExtendScalars.map (AlgHom.id R A)
              (_root_.LieAlgebra.SpecialLinear.sl ι R).incl)
              (D i (w.1.coeff i) ⊗ₜ[R]
                _root_.LieAlgebra.SpecialLinear.singleSubSingle i i₀ (1 : R)) =
            D i (w.1.coeff i) ⊗ₜ[R] Matrix.single i i (1 : R) -
              D i (w.1.coeff i) ⊗ₜ[R] Matrix.single i₀ i₀ (1 : R) := by
        rw [_root_.LieAlgebra.ExtendScalars.map_apply_tmul, AlgHom.id_apply,
          LieSubalgebra.coe_incl, _root_.LieAlgebra.SpecialLinear.val_singleSubSingle,
          TensorProduct.tmul_sub]
      simp_rw [hsub, Finset.sum_sub_distrib]
      have hdiv : ∑ i : ι, D i (w.1.coeff i) ⊗ₜ[R] Matrix.single i₀ i₀ (1 : R) = 0 := by
        rw [← TensorProduct.sum_tmul]; have hw0 : ∑ i : ι, D i (w.1.coeff i) = 0 := w.2
        rw [hw0, TensorProduct.zero_tmul]
      rw [hdiv, sub_zero]
    rw [hdiag, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum]
    have hoff :
        (∑ j : ι, (_root_.LieAlgebra.ExtendScalars.map (AlgHom.id R A)
            (_root_.LieAlgebra.SpecialLinear.sl ι R).incl)
            (if hij : i = j then 0 else
              D i (w.1.coeff j) ⊗ₜ[R]
                _root_.LieAlgebra.SpecialLinear.single i j hij (1 : R))) =
          ∑ j : ι, if i = j then (0 : A ⊗[R] Matrix ι ι R) else
            D i (w.1.coeff j) ⊗ₜ[R] Matrix.single i j (1 : R) :=
      Finset.sum_congr rfl fun j _ ↦ by
        split_ifs with hij
        · exact map_zero _
        · rw [_root_.LieAlgebra.ExtendScalars.map_apply_tmul, AlgHom.id_apply,
            LieSubalgebra.coe_incl, _root_.LieAlgebra.SpecialLinear.val_single]
    rw [hoff, ← Finset.add_sum_erase Finset.univ
      (fun j : ι ↦ D i (w.1.coeff j) ⊗ₜ[R] Matrix.single i j (1 : R)) (Finset.mem_univ i),
      add_comm]
    congr 1
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [↓reduceIte, zero_add]
    exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1.symm]
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hne)
    simp [crossedHomLinear, GeneralizedWitt.crossedHom_apply]

/-- Canonical `sl`-valued crossed homomorphism
`GeneralizedSpecial hcomm → A ⊗[R] LieAlgebra.SpecialLinear.sl ι R` restricting
`GeneralizedWitt.crossedHom hcomm`. -/
noncomputable def crossedHom :
    _root_.LieAlgebra.CrossedHom
      (LeibnizPair.scalarAction (anchor hcomm) (_root_.LieAlgebra.SpecialLinear.sl ι R)) where
  toLinearMap := crossedHomLinear hcomm
  map_lie_crossed' w z := by
    apply extendScalars_sl_incl_injective (R := R) (A := A) (ι := ι)
    let ιsl := _root_.LieAlgebra.ExtendScalars.map (AlgHom.id R A)
      (_root_.LieAlgebra.SpecialLinear.sl ι R).incl
    have hcomm_act (u : GeneralizedSpecial hcomm)
        (t : A ⊗[R] _root_.LieAlgebra.SpecialLinear.sl ι R) :
        ιsl (LeibnizPair.scalarAction (anchor hcomm)
            (_root_.LieAlgebra.SpecialLinear.sl ι R) u t) =
          scalarLieAction R A (GeneralizedWitt hcomm) (Matrix ι ι R) u.1 (ιsl t) :=
      t.inductionOn (fun _ _ ↦ rfl) (fun _ _ ih₁ ih₂ ↦ by simp only [map_add, ih₁, ih₂])
    change ιsl (crossedHomLinear hcomm ⁅w, z⁆) =
      ιsl (LeibnizPair.scalarAction (anchor hcomm) (_root_.LieAlgebra.SpecialLinear.sl ι R) w
          (crossedHomLinear hcomm z) -
        LeibnizPair.scalarAction (anchor hcomm) (_root_.LieAlgebra.SpecialLinear.sl ι R) z
          (crossedHomLinear hcomm w) +
        ⁅crossedHomLinear hcomm w, crossedHomLinear hcomm z⁆)
    rw [map_add, map_sub, hcomm_act w, hcomm_act z, ιsl.map_lie]
    rw [extendScalars_incl_crossedHomLinear hcomm ⁅w, z⁆,
      extendScalars_incl_crossedHomLinear hcomm z,
      extendScalars_incl_crossedHomLinear hcomm w]
    exact (GeneralizedWitt.crossedHom hcomm).map_lie_crossed w.1 z.1

/-- Postcomposing `GeneralizedSpecial.crossedHom hcomm` with the inclusion
`A ⊗[R] sl ι R → A ⊗[R] Matrix ι ι R` recovers the restriction of
`GeneralizedWitt.crossedHom hcomm`. -/
@[simp, grind =] theorem extendScalars_incl_crossedHom (w : GeneralizedSpecial hcomm) :
    _root_.LieAlgebra.ExtendScalars.map (AlgHom.id R A)
        (_root_.LieAlgebra.SpecialLinear.sl ι R).incl
        (crossedHom hcomm w) =
      GeneralizedWitt.crossedHom hcomm w.1 :=
  extendScalars_incl_crossedHomLinear hcomm w
end CrossedHom
end GeneralizedSpecial
end SpecialAlgebra

namespace GeneralizedSpecial
section Functors
attribute [local instance 100] LieRing.ofAssociativeRing
variable {R : Type u} {A : Type r} {ι : Type v} [CommRing R] [CommRing A] [Algebra R A]
  [Fintype ι] [DecidableEq ι] {D : ι → Derivation R A A} (hcomm : ∀ i j, ⁅D i, D j⁆ = 0)

/-- Generalized Shen–Larsson bifunctor
`LieModCat.{u} R (sl ι R) × ARepCat.{u} (anchor hcomm) ⥤ ARepCat.{u} (anchor hcomm)`. -/
noncomputable def shenLarssonBifunctor :
    LieModCat.{u} R (_root_.LieAlgebra.SpecialLinear.sl ι R) ×
      LeibnizPair.ARepCat.{u} (anchor hcomm) ⥤ LeibnizPair.ARepCat.{u} (anchor hcomm) :=
  LeibnizPair.leibnizShenLarssonBifunctor (crossedHom hcomm)
/-- Definitional unfolding of `GeneralizedSpecial.shenLarssonBifunctor`. -/
theorem shenLarssonBifunctor_def :
    shenLarssonBifunctor hcomm = LeibnizPair.leibnizShenLarssonBifunctor (crossedHom hcomm) := rfl
@[simp, grind =] theorem shenLarssonBifunctor_obj
    (V : LieModCat.{u} R (_root_.LieAlgebra.SpecialLinear.sl ι R))
    (M : LeibnizPair.ARepCat.{u} (anchor hcomm)) :
    (shenLarssonBifunctor hcomm).obj (V, M) =
      LeibnizPair.ARepCat.of (M.rep.twist (crossedHom hcomm) V) := rfl

/-- Twisting endofunctor on `ARepCat.{u} (anchor hcomm)` for a fixed `sl ι R`-module `V`. -/
noncomputable def shenLarssonTwistingFunctor
    (V : LieModCat.{u} R (_root_.LieAlgebra.SpecialLinear.sl ι R)) :
    LeibnizPair.ARepCat.{u} (anchor hcomm) ⥤ LeibnizPair.ARepCat.{u} (anchor hcomm) :=
  LeibnizPair.leibnizShenLarssonTwistingFunctor (crossedHom hcomm) V
/-- Definitional unfolding of `GeneralizedSpecial.shenLarssonTwistingFunctor`. -/
theorem shenLarssonTwistingFunctor_def
    (V : LieModCat.{u} R (_root_.LieAlgebra.SpecialLinear.sl ι R)) :
    shenLarssonTwistingFunctor hcomm V =
      LeibnizPair.leibnizShenLarssonTwistingFunctor (crossedHom hcomm) V := rfl
@[simp, grind =] theorem shenLarssonTwistingFunctor_obj
    (V : LieModCat.{u} R (_root_.LieAlgebra.SpecialLinear.sl ι R))
    (M : LeibnizPair.ARepCat.{u} (anchor hcomm)) :
    (shenLarssonTwistingFunctor hcomm V).obj M =
      LeibnizPair.ARepCat.of (M.rep.twist (crossedHom hcomm) V) := rfl
end Functors

section NaturalFunctor
attribute [local instance 100] LieRing.ofAssociativeRing
variable {R A : Type u} {ι : Type v} [CommRing R] [CommRing A] [Algebra R A]
  [Fintype ι] [DecidableEq ι] {D : ι → Derivation R A A} (hcomm : ∀ i j, ⁅D i, D j⁆ = 0)

/-- Natural Shen–Larsson functor
`LieModCat.{u} R (sl ι R) ⥤ ARepCat.{u} (anchor hcomm)`. -/
noncomputable def shenLarssonNaturalFunctor :
    LieModCat.{u} R (_root_.LieAlgebra.SpecialLinear.sl ι R) ⥤
      LeibnizPair.ARepCat.{u} (anchor hcomm) :=
  LeibnizPair.leibnizShenLarssonNaturalFunctor (crossedHom hcomm)
/-- Definitional unfolding of `GeneralizedSpecial.shenLarssonNaturalFunctor`. -/
theorem shenLarssonNaturalFunctor_def :
    shenLarssonNaturalFunctor hcomm =
      LeibnizPair.leibnizShenLarssonNaturalFunctor (crossedHom hcomm) := rfl
@[simp, grind =] theorem shenLarssonNaturalFunctor_obj
    (V : LieModCat.{u} R (_root_.LieAlgebra.SpecialLinear.sl ι R)) :
    (shenLarssonNaturalFunctor hcomm).obj V =
      LeibnizPair.ARepCat.of
        ((LeibnizPair.AdmissibleRep.natural (anchor hcomm)).twist (crossedHom hcomm) V) := rfl
end NaturalFunctor
end GeneralizedSpecial

/-! ### 2. Hamiltonian map, Poisson bracket, and generalized Hamiltonian algebra -/

namespace GeneralizedWitt
section Poisson
variable {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A] [Fintype ι]
/-- Canonical Poisson bracket
`{a, b} = ∑ i, (D (.inl i) a * D (.inr i) b - D (.inr i) a * D (.inl i) b)`. -/
def poissonBracket (D : ι ⊕ ι → Derivation R A A) (a b : A) : A :=
  ∑ i : ι, (D (.inl i) a * D (.inr i) b - D (.inr i) a * D (.inl i) b)
/-- Definitional unfolding of `GeneralizedWitt.poissonBracket`. -/
theorem poissonBracket_def (D : ι ⊕ ι → Derivation R A A) (a b : A) :
    poissonBracket D a b =
      ∑ i : ι, (D (.inl i) a * D (.inr i) b - D (.inr i) a * D (.inl i) b) := rfl
end Poisson

section HamiltonianMap
variable {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A] [Fintype ι] [DecidableEq ι]
  {D : ι ⊕ ι → Derivation R A A} (hcomm : ∀ p q, ⁅D p, D q⁆ = 0)

/-- Hamiltonian vector field map `A →ₗ[R] GeneralizedWitt hcomm` sending
`a ↦ ∑ i, (D (.inl i) a • basisVec (.inr i) - D (.inr i) a • basisVec (.inl i))`. -/
def hamiltonianMap : A →ₗ[R] GeneralizedWitt hcomm where
  toFun a := ∑ i : ι, (D (.inl i) a • basisVec (hcomm := hcomm) (.inr i) -
    D (.inr i) a • basisVec (hcomm := hcomm) (.inl i))
  map_add' a b := by
    simp only [map_add, add_smul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by abel
  map_smul' c a := by
    simp only [Derivation.map_smul, smul_assoc, RingHom.id_apply, Finset.smul_sum, smul_sub]

/-- Definitional unfolding of `GeneralizedWitt.hamiltonianMap`. -/
theorem hamiltonianMap_def (a : A) :
    hamiltonianMap hcomm a = ∑ i : ι, (D (.inl i) a • basisVec (hcomm := hcomm) (.inr i) -
      D (.inr i) a • basisVec (hcomm := hcomm) (.inl i)) := rfl
@[simp, grind =] theorem coeff_hamiltonianMap_inl (a : A) (i : ι) :
    (hamiltonianMap hcomm a).coeff (.inl i) = -D (.inr i) a := by
  simp [hamiltonianMap, coeff_sum]
@[simp, grind =] theorem coeff_hamiltonianMap_inr (a : A) (i : ι) :
    (hamiltonianMap hcomm a).coeff (.inr i) = D (.inl i) a := by
  simp [hamiltonianMap, coeff_sum]

/-- Every Hamiltonian vector field `hamiltonianMap hcomm a` is divergence-free. -/
@[grind =] theorem divMap_hamiltonianMap (a : A) :
    divMap hcomm (hamiltonianMap hcomm a) = 0 := by
  rw [divMap_apply, Fintype.sum_sum_type]
  simp only [coeff_hamiltonianMap_inl, coeff_hamiltonianMap_inr, map_neg, Finset.sum_neg_distrib]
  have h : ∑ i : ι, D (.inl i) (D (.inr i) a) = ∑ i : ι, D (.inr i) (D (.inl i) a) :=
    Finset.sum_congr rfl fun i _ ↦ deriv_comm hcomm (.inl i) (.inr i) a
  rw [h, neg_add_cancel]

/-- The anchor action of `hamiltonianMap hcomm a` on `b` equals `poissonBracket D a b`. -/
theorem lie_base_hamiltonianMap (a b : A) :
    ⁅hamiltonianMap hcomm a, b⁆ = poissonBracket D a b := by
  rw [lie_base_apply, Fintype.sum_sum_type, poissonBracket_def]
  simp only [coeff_hamiltonianMap_inl, coeff_hamiltonianMap_inr, neg_mul, Finset.sum_neg_distrib,
    Finset.sum_sub_distrib]
  abel

/-- Bracket closure of Hamiltonian vector fields:
`⁅hamiltonianMap hcomm a, hamiltonianMap hcomm b⁆ = hamiltonianMap hcomm (poissonBracket D a b)`. -/
@[simp, grind =] theorem lie_hamiltonianMap (a b : A) :
    ⁅hamiltonianMap hcomm a, hamiltonianMap hcomm b⁆ =
      hamiltonianMap hcomm (poissonBracket D a b) := by
  ext p; rcases p with k | k
  · rw [coeff_lie, Fintype.sum_sum_type, coeff_hamiltonianMap_inl hcomm (poissonBracket D a b) k,
      poissonBracket_def, map_sum (D (.inr k)), ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [coeff_hamiltonianMap_inl, coeff_hamiltonianMap_inr, map_neg, map_sub,
      Derivation.leibniz, smul_eq_mul]
    rw [deriv_comm hcomm (.inl i) (.inr k) b, deriv_comm hcomm (.inl i) (.inr k) a,
      deriv_comm hcomm (.inr i) (.inr k) b, deriv_comm hcomm (.inr i) (.inr k) a]; ring
  · rw [coeff_lie, Fintype.sum_sum_type, coeff_hamiltonianMap_inr hcomm (poissonBracket D a b) k,
      poissonBracket_def, map_sum (D (.inl k)), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [coeff_hamiltonianMap_inl, coeff_hamiltonianMap_inr, map_sub,
      Derivation.leibniz, smul_eq_mul]
    rw [deriv_comm hcomm (.inl i) (.inl k) b, deriv_comm hcomm (.inl i) (.inl k) a,
      deriv_comm hcomm (.inr i) (.inl k) b, deriv_comm hcomm (.inr i) (.inl k) a]; ring
end HamiltonianMap
end GeneralizedWitt

section HamiltonianAlgebra
variable {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A] [Fintype ι] [DecidableEq ι]
  {D : ι ⊕ ι → Derivation R A A} (hcomm : ∀ p q, ⁅D p, D q⁆ = 0)

/-- Generalized Hamiltonian Cartan-type Lie subalgebra
`ℋ_ι(A, D) = { hamiltonianMap hcomm a | a ∈ A } ⊆ GeneralizedWitt hcomm`. -/
def GeneralizedHamiltonian : LieSubalgebra R (GeneralizedWitt hcomm) where
  __ := LinearMap.range (GeneralizedWitt.hamiltonianMap hcomm)
  lie_mem' {w z} hw hz := by
    rcases hw with ⟨a, rfl⟩; rcases hz with ⟨b, rfl⟩
    exact ⟨GeneralizedWitt.poissonBracket D a b,
      (GeneralizedWitt.lie_hamiltonianMap hcomm a b).symm⟩

namespace GeneralizedHamiltonian

@[simp, grind =] theorem mem_iff (w : GeneralizedWitt hcomm) :
    w ∈ GeneralizedHamiltonian hcomm ↔ ∃ a : A, GeneralizedWitt.hamiltonianMap hcomm a = w :=
  Iff.rfl

/-- Every element of `GeneralizedHamiltonian hcomm` lies in `GeneralizedSpecial hcomm`. -/
theorem le_generalizedSpecial : GeneralizedHamiltonian hcomm ≤ GeneralizedSpecial hcomm := by
  rintro w ⟨a, rfl⟩; exact GeneralizedWitt.divMap_hamiltonianMap hcomm a

/-- Leibniz-pair anchor `GeneralizedHamiltonian hcomm →ₗ⁅R⁆ Derivation R A A` obtained by
restricting the Lie–Rinehart anchor of `GeneralizedWitt hcomm`. -/
def anchor : GeneralizedHamiltonian hcomm →ₗ⁅R⁆ Derivation R A A :=
  (_root_.LieRinehartAlgebra.anchor R A (GeneralizedWitt hcomm)).toLieHom.comp
    (GeneralizedHamiltonian hcomm).incl
@[simp, grind =] theorem anchor_apply (w : GeneralizedHamiltonian hcomm) (a : A) :
    anchor hcomm w a = ⁅w.1, a⁆ := rfl

section CrossedHom
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Symplectic Levi element `E_{inl k, inl l} - E_{inr l, inr k} ∈ sp ι R`. -/
def spLevi (k l : ι) : _root_.LieAlgebra.Symplectic.sp ι R :=
  ⟨Matrix.single (.inl k) (.inl l) (1 : R) - Matrix.single (.inr l) (.inr k) (1 : R),
    Matrix.single_inl_inl_sub_single_inr_inr_mem_sp k l⟩
/-- Symplectic upper-right diagonal element `E_{inl k, inr k} ∈ sp ι R`. -/
def spDiagUR (k : ι) : _root_.LieAlgebra.Symplectic.sp ι R :=
  ⟨Matrix.single (.inl k) (.inr k) (1 : R), Matrix.single_inl_inr_mem_sp k⟩
/-- Symplectic upper-right symmetric pair `E_{inl k, inr l} + E_{inl l, inr k} ∈ sp ι R`. -/
def spPairUR (k l : ι) : _root_.LieAlgebra.Symplectic.sp ι R :=
  ⟨Matrix.single (.inl k) (.inr l) (1 : R) + Matrix.single (.inl l) (.inr k) (1 : R), by
    rw [Matrix.mem_symplecticLieAlgebra_iff]
    refine ⟨fun a b ↦ ?_, fun a b ↦ ?_, fun a b ↦ ?_⟩ <;> simp [Matrix.single_apply]
    grind⟩
/-- Symplectic lower-left diagonal element `E_{inr k, inl k} ∈ sp ι R`. -/
def spDiagLL (k : ι) : _root_.LieAlgebra.Symplectic.sp ι R :=
  ⟨Matrix.single (.inr k) (.inl k) (1 : R), Matrix.single_inr_inl_mem_sp k⟩
/-- Symplectic lower-left symmetric pair `E_{inr k, inl l} + E_{inr l, inl k} ∈ sp ι R`. -/
def spPairLL (k l : ι) : _root_.LieAlgebra.Symplectic.sp ι R :=
  ⟨Matrix.single (.inr k) (.inl l) (1 : R) + Matrix.single (.inr l) (.inl k) (1 : R), by
    rw [Matrix.mem_symplecticLieAlgebra_iff]
    refine ⟨fun a b ↦ ?_, fun a b ↦ ?_, fun a b ↦ ?_⟩ <;> simp [Matrix.single_apply]
    grind⟩

private def spRetractMat (e : ι ≃ Fin (Fintype.card ι)) (M : Matrix (ι ⊕ ι) (ι ⊕ ι) R) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) R :=
  Matrix.of fun p q ↦ match p, q with
    | .inl k, .inl l => M (.inl k) (.inl l)
    | .inr k, .inr l => -M (.inl l) (.inl k)
    | .inl k, .inr l => if e k ≤ e l then M (.inl k) (.inr l) else M (.inl l) (.inr k)
    | .inr k, .inl l => if e k ≤ e l then M (.inr k) (.inl l) else M (.inr l) (.inl k)

private def spRetract (e : ι ≃ Fin (Fintype.card ι)) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) R →ₗ[R] _root_.LieAlgebra.Symplectic.sp ι R where
  toFun M := ⟨spRetractMat e M, by
    rw [Matrix.mem_symplecticLieAlgebra_iff]
    have hsym (f : ι → ι → R) (i j : ι) :
        (if e i ≤ e j then f i j else f j i) = if e j ≤ e i then f j i else f i j := by
      by_cases h1 : e i ≤ e j <;> by_cases h2 : e j ≤ e i
      · simp [e.injective (le_antisymm h1 h2)]
      · simp [h1, h2]
      · simp [h1, h2]
      · exact (h1 (le_of_not_ge h2)).elim
    exact ⟨fun i j ↦ hsym (fun a b ↦ M (.inl a) (.inr b)) i j,
      fun i j ↦ hsym (fun a b ↦ M (.inr a) (.inl b)) i j, fun _ _ ↦ rfl⟩⟩
  map_add' M N := Subtype.ext <| Matrix.ext fun p q ↦ by
    change spRetractMat e (M + N) p q = spRetractMat e M p q + spRetractMat e N p q
    rcases p with k | k <;> rcases q with l | l
    · rfl
    · simp only [spRetractMat, Matrix.of_apply, Matrix.add_apply]; split_ifs <;> rfl
    · simp only [spRetractMat, Matrix.of_apply, Matrix.add_apply]; split_ifs <;> rfl
    · exact neg_add _ _
  map_smul' c M := Subtype.ext <| Matrix.ext fun p q ↦ by
    change spRetractMat e (c • M) p q = c * spRetractMat e M p q
    rcases p with k | k <;> rcases q with l | l
    · rfl
    · simp only [spRetractMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> rfl
    · simp only [spRetractMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> rfl
    · exact (mul_neg c (M (.inl l) (.inl k))).symm

private lemma spRetract_incl (e : ι ≃ Fin (Fintype.card ι))
    (X : _root_.LieAlgebra.Symplectic.sp ι R) :
    spRetract e (X : Matrix (ι ⊕ ι) (ι ⊕ ι) R) = X := by
  obtain ⟨hUR, hLL, hDR⟩ :=
    (Matrix.mem_symplecticLieAlgebra_iff (X : Matrix (ι ⊕ ι) (ι ⊕ ι) R)).mp X.2
  refine Subtype.ext <| Matrix.ext fun p q ↦ ?_
  rcases p with k | k <;> rcases q with l | l
  · rfl
  · simp only [spRetract, LinearMap.coe_mk, AddHom.coe_mk, spRetractMat, Matrix.of_apply]
    split_ifs <;> [rfl; exact hUR l k]
  · simp only [spRetract, LinearMap.coe_mk, AddHom.coe_mk, spRetractMat, Matrix.of_apply]
    split_ifs <;> [rfl; exact hLL l k]
  · exact (hDR k l).symm

/-- The base-change Lie homomorphism `A ⊗[R] sp ι R →ₗ⁅R⁆ A ⊗[R] Matrix (ι ⊕ ι) (ι ⊕ ι) R` is
injective over every commutative ring `R`. -/
theorem extendScalars_sp_incl_injective :
    Function.Injective
      (_root_.LieAlgebra.ExtendScalars.map (AlgHom.id R A)
        (_root_.LieAlgebra.Symplectic.sp ι R).incl) := by
  obtain ⟨e⟩ := Fintype.truncEquivFin ι
  let ret : A ⊗[R] Matrix (ι ⊕ ι) (ι ⊕ ι) R →ₗ[R] A ⊗[R] _root_.LieAlgebra.Symplectic.sp ι R :=
    TensorProduct.map (LinearMap.id : A →ₗ[R] A) (spRetract e)
  have hcomp : ret.comp
      (_root_.LieAlgebra.ExtendScalars.map (AlgHom.id R A)
        (_root_.LieAlgebra.Symplectic.sp ι R).incl).toLinearMap = LinearMap.id :=
    TensorProduct.ext' fun a X ↦ by
      change a ⊗ₜ[R] spRetract e (X : Matrix (ι ⊕ ι) (ι ⊕ ι) R) = a ⊗ₜ[R] X; rw [spRetract_incl]
  exact Function.LeftInverse.injective fun z ↦ LinearMap.congr_fun hcomp z

/-- Explicit `R`-linear lift `GeneralizedHamiltonian hcomm →ₗ[R] A ⊗[R] sp ι R` sending `w` to
the symplectic tensor whose entries are `D p (w.coeff q)`. -/
noncomputable def crossedHomLinear :
    GeneralizedHamiltonian hcomm →ₗ[R] A ⊗[R] _root_.LieAlgebra.Symplectic.sp ι R :=
  let e : ι ≃ Fin (Fintype.card ι) := (Fintype.truncEquivFin ι).out
  { toFun := fun w ↦
      (∑ k : ι, ∑ l : ι, D (.inl k) (w.1.coeff (.inl l)) ⊗ₜ[R] spLevi k l) +
        (∑ k : ι, D (.inl k) (w.1.coeff (.inr k)) ⊗ₜ[R] spDiagUR k) +
        (∑ k : ι, ∑ l : ι, if e k < e l then
            D (.inl k) (w.1.coeff (.inr l)) ⊗ₜ[R] spPairUR k l else 0) +
        (∑ k : ι, D (.inr k) (w.1.coeff (.inl k)) ⊗ₜ[R] spDiagLL k) +
        (∑ k : ι, ∑ l : ι, if e k < e l then
            D (.inr k) (w.1.coeff (.inl l)) ⊗ₜ[R] spPairLL k l else 0)
    map_add' := fun w z ↦ by
      have hcoe : (w + z).1 = w.1 + z.1 := rfl
      simp only [hcoe, GeneralizedWitt.coeff_add, map_add, TensorProduct.add_tmul,
        Finset.sum_add_distrib]
      have hite (f g : ι → ι → A ⊗[R] _root_.LieAlgebra.Symplectic.sp ι R) :
          (∑ k : ι, ∑ l : ι, if e k < e l then f k l + g k l else 0) =
            (∑ k : ι, ∑ l : ι, if e k < e l then f k l else 0) +
              (∑ k : ι, ∑ l : ι, if e k < e l then g k l else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ ↦ by split_ifs <;> simp
      rw [hite (fun k l ↦ D (.inl k) (w.1.coeff (.inr l)) ⊗ₜ[R] spPairUR k l)
            (fun k l ↦ D (.inl k) (z.1.coeff (.inr l)) ⊗ₜ[R] spPairUR k l),
        hite (fun k l ↦ D (.inr k) (w.1.coeff (.inl l)) ⊗ₜ[R] spPairLL k l)
            (fun k l ↦ D (.inr k) (z.1.coeff (.inl l)) ⊗ₜ[R] spPairLL k l)]
      abel
    map_smul' := fun c w ↦ by
      have hcoe : (c • w).1 = c • w.1 := rfl
      simp only [hcoe, GeneralizedWitt.coeff_smul_R, Derivation.map_smul,
        TensorProduct.smul_tmul', RingHom.id_apply, smul_add, Finset.smul_sum]
      have hite (f : ι → ι → A ⊗[R] _root_.LieAlgebra.Symplectic.sp ι R) :
          (∑ k : ι, ∑ l : ι, if e k < e l then c • f k l else 0) =
            ∑ k : ι, ∑ l : ι, c • (if e k < e l then f k l else 0) :=
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by split_ifs <;> simp
      simp only [← TensorProduct.smul_tmul']
      rw [hite (fun k l ↦ D (.inl k) (w.1.coeff (.inr l)) ⊗ₜ[R] spPairUR k l),
        hite (fun k l ↦ D (.inr k) (w.1.coeff (.inl l)) ⊗ₜ[R] spPairLL k l)] }

omit [DecidableEq ι] in
private lemma sum_symm_pair_split (e : ι ≃ Fin (Fintype.card ι)) (f : ι → ι → A)
    (hf : ∀ k l, f k l = f l k) (M : ι → ι → Matrix (ι ⊕ ι) (ι ⊕ ι) R) :
    (∑ k : ι, f k k ⊗ₜ[R] M k k) +
      (∑ k : ι, ∑ l : ι, if e k < e l then f k l ⊗ₜ[R] (M k l + M l k) else 0) =
      ∑ k : ι, ∑ l : ι, f k l ⊗ₜ[R] M k l := by
  classical
  have h1 :
      (∑ k : ι, ∑ l : ι, if e k < e l then f k l ⊗ₜ[R] (M k l + M l k) else 0) =
        (∑ k : ι, ∑ l : ι, if e k < e l then f k l ⊗ₜ[R] M k l else 0) +
          (∑ k : ι, ∑ l : ι, if e l < e k then f k l ⊗ₜ[R] M k l else 0) := by
    have hsplit :
        (∑ k : ι, ∑ l : ι, if e k < e l then f k l ⊗ₜ[R] (M k l + M l k) else 0) =
          (∑ k : ι, ∑ l : ι, if e k < e l then f k l ⊗ₜ[R] M k l else 0) +
            (∑ k : ι, ∑ l : ι, if e k < e l then f k l ⊗ₜ[R] M l k else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ by split_ifs <;> simp [TensorProduct.tmul_add]
    rw [hsplit]; congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by rw [hf l k]
  rw [h1, ← add_assoc]
  have hdiag :
      (∑ k : ι, f k k ⊗ₜ[R] M k k) =
        ∑ k : ι, ∑ l : ι, if e k = e l then f k l ⊗ₜ[R] M k l else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single k]
    · simp
    · intro l _ hlk; have hne : e k ≠ e l := fun h ↦ hlk (e.injective h).symm; simp [hne]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  rw [hdiag, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rcases lt_trichotomy (e k) (e l) with hlt | heq | hgt
  · simp [hlt, ne_of_lt hlt, not_lt.mpr (le_of_lt hlt)]
  · simp [heq]
  · simp [hgt, ne_of_gt hgt, not_lt.mpr (le_of_lt hgt)]

private lemma extendScalars_incl_crossedHomLinear (w : GeneralizedHamiltonian hcomm) :
    _root_.LieAlgebra.ExtendScalars.map (AlgHom.id R A)
        (_root_.LieAlgebra.Symplectic.sp ι R).incl
        (crossedHomLinear hcomm w) =
      GeneralizedWitt.crossedHom hcomm w.1 := by
  rcases w with ⟨_, a, rfl⟩
  let e : ι ≃ Fin (Fintype.card ι) := (Fintype.truncEquivFin ι).out
  let ιsp := _root_.LieAlgebra.ExtendScalars.map (AlgHom.id R A)
    (_root_.LieAlgebra.Symplectic.sp ι R).incl
  let ha := GeneralizedWitt.hamiltonianMap hcomm a
  have hL : ιsp (∑ k : ι, ∑ l : ι, D (.inl k) (ha.coeff (.inl l)) ⊗ₜ[R] spLevi k l) =
      (∑ k : ι, ∑ l : ι,
        D (.inl k) (ha.coeff (.inl l)) ⊗ₜ[R] Matrix.single (.inl k) (.inl l) 1) +
      (∑ k : ι, ∑ l : ι,
        D (.inr k) (ha.coeff (.inr l)) ⊗ₜ[R] Matrix.single (.inr k) (.inr l) 1) := by
    simp only [map_sum, ιsp, _root_.LieAlgebra.ExtendScalars.map_apply_tmul, AlgHom.id_apply,
      LieSubalgebra.coe_incl, spLevi, TensorProduct.tmul_sub, Finset.sum_sub_distrib]
    rw [sub_eq_add_neg]; congr 1
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← TensorProduct.neg_tmul]; congr 1
    simp only [ha, GeneralizedWitt.coeff_hamiltonianMap_inl,
      GeneralizedWitt.coeff_hamiltonianMap_inr, map_neg, neg_neg]
    exact GeneralizedWitt.deriv_comm hcomm (.inl l) (.inr k) a
  have hblock (diag : ι → _root_.LieAlgebra.Symplectic.sp ι R)
      (pair : ι → ι → _root_.LieAlgebra.Symplectic.sp ι R) (f : ι → ι → A)
      (M : ι → ι → Matrix (ι ⊕ ι) (ι ⊕ ι) R) (hf : ∀ k l, f k l = f l k)
      (hd : ∀ k, (diag k : Matrix (ι ⊕ ι) (ι ⊕ ι) R) = M k k)
      (hp : ∀ k l, (pair k l : Matrix (ι ⊕ ι) (ι ⊕ ι) R) = M k l + M l k) :
      ιsp (∑ k : ι, f k k ⊗ₜ[R] diag k) +
        ιsp (∑ k : ι, ∑ l : ι, if e k < e l then f k l ⊗ₜ[R] pair k l else 0) =
        ∑ k : ι, ∑ l : ι, f k l ⊗ₜ[R] M k l := by
    have hmap : ιsp (∑ k : ι, ∑ l : ι, if e k < e l then f k l ⊗ₜ[R] pair k l else 0) =
        ∑ k : ι, ∑ l : ι, if e k < e l then f k l ⊗ₜ[R] (M k l + M l k) else 0 := by
      simp only [map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
        split_ifs
        · simp [ιsp, hp k l]
        · exact map_zero _
    rw [hmap]
    simp only [map_sum, ιsp, _root_.LieAlgebra.ExtendScalars.map_apply_tmul, AlgHom.id_apply,
      LieSubalgebra.coe_incl, hd]
    exact sum_symm_pair_split e f hf M
  have hUR := hblock spDiagUR spPairUR (fun k l ↦ D (.inl k) (ha.coeff (.inr l)))
    (fun k l ↦ Matrix.single (.inl k) (.inr l) 1)
    (fun k l ↦ by
      simp only [ha, GeneralizedWitt.coeff_hamiltonianMap_inr]
      exact GeneralizedWitt.deriv_comm hcomm (.inl k) (.inl l) a)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl)
  have hLL := hblock spDiagLL spPairLL (fun k l ↦ D (.inr k) (ha.coeff (.inl l)))
    (fun k l ↦ Matrix.single (.inr k) (.inl l) 1)
    (fun k l ↦ by
      simp only [ha, GeneralizedWitt.coeff_hamiltonianMap_inl, map_neg]
      exact congrArg Neg.neg (GeneralizedWitt.deriv_comm hcomm (.inr k) (.inr l) a))
    (fun _ ↦ rfl) (fun _ _ ↦ rfl)
  change ιsp (crossedHomLinear hcomm ⟨ha, ⟨a, rfl⟩⟩) = _
  rw [GeneralizedWitt.crossedHom_apply, Fintype.sum_sum_type]
  simp_rw [Fintype.sum_sum_type, Finset.sum_add_distrib]
  have hgoal : ιsp (crossedHomLinear hcomm ⟨ha, ⟨a, rfl⟩⟩) =
      ιsp (∑ k : ι, ∑ l : ι, D (.inl k) (ha.coeff (.inl l)) ⊗ₜ[R] spLevi k l) +
        (ιsp (∑ k : ι, D (.inl k) (ha.coeff (.inr k)) ⊗ₜ[R] spDiagUR k) +
          ιsp (∑ k : ι, ∑ l : ι, if e k < e l then
            D (.inl k) (ha.coeff (.inr l)) ⊗ₜ[R] spPairUR k l else 0)) +
        (ιsp (∑ k : ι, D (.inr k) (ha.coeff (.inl k)) ⊗ₜ[R] spDiagLL k) +
          ιsp (∑ k : ι, ∑ l : ι, if e k < e l then
            D (.inr k) (ha.coeff (.inl l)) ⊗ₜ[R] spPairLL k l else 0)) := by
    change ιsp ((((_ + _) + _) + _) + _) = _; simp only [map_add]; abel
  rw [hgoal, hL, hUR, hLL]; abel

/-- Canonical `sp`-valued crossed homomorphism
`GeneralizedHamiltonian hcomm → A ⊗[R] LieAlgebra.Symplectic.sp ι R` restricting
`GeneralizedWitt.crossedHom hcomm`. -/
noncomputable def crossedHom :
    _root_.LieAlgebra.CrossedHom
      (LeibnizPair.scalarAction (anchor hcomm) (_root_.LieAlgebra.Symplectic.sp ι R)) where
  toLinearMap := crossedHomLinear hcomm
  map_lie_crossed' w z := by
    apply extendScalars_sp_incl_injective (R := R) (A := A) (ι := ι)
    let ιsp := _root_.LieAlgebra.ExtendScalars.map (AlgHom.id R A)
      (_root_.LieAlgebra.Symplectic.sp ι R).incl
    have hcomm_act (u : GeneralizedHamiltonian hcomm)
        (t : A ⊗[R] _root_.LieAlgebra.Symplectic.sp ι R) :
        ιsp (LeibnizPair.scalarAction (anchor hcomm)
            (_root_.LieAlgebra.Symplectic.sp ι R) u t) =
          scalarLieAction R A (GeneralizedWitt hcomm) (Matrix (ι ⊕ ι) (ι ⊕ ι) R) u.1 (ιsp t) :=
      t.inductionOn (fun _ _ ↦ rfl) (fun _ _ ih₁ ih₂ ↦ by simp only [map_add, ih₁, ih₂])
    change ιsp (crossedHomLinear hcomm ⁅w, z⁆) =
      ιsp (LeibnizPair.scalarAction (anchor hcomm) (_root_.LieAlgebra.Symplectic.sp ι R) w
          (crossedHomLinear hcomm z) -
        LeibnizPair.scalarAction (anchor hcomm) (_root_.LieAlgebra.Symplectic.sp ι R) z
          (crossedHomLinear hcomm w) + ⁅crossedHomLinear hcomm w, crossedHomLinear hcomm z⁆)
    rw [map_add, map_sub, hcomm_act w, hcomm_act z, ιsp.map_lie,
      extendScalars_incl_crossedHomLinear hcomm ⁅w, z⁆,
      extendScalars_incl_crossedHomLinear hcomm z, extendScalars_incl_crossedHomLinear hcomm w]
    exact (GeneralizedWitt.crossedHom hcomm).map_lie_crossed w.1 z.1

/-- Postcomposing `GeneralizedHamiltonian.crossedHom hcomm` with the inclusion
`A ⊗[R] sp ι R → A ⊗[R] Matrix (ι ⊕ ι) (ι ⊕ ι) R` recovers the restriction of
`GeneralizedWitt.crossedHom hcomm`. -/
@[simp, grind =] theorem extendScalars_incl_crossedHom (w : GeneralizedHamiltonian hcomm) :
    _root_.LieAlgebra.ExtendScalars.map (AlgHom.id R A)
        (_root_.LieAlgebra.Symplectic.sp ι R).incl
        (crossedHom hcomm w) =
      GeneralizedWitt.crossedHom hcomm w.1 :=
  extendScalars_incl_crossedHomLinear hcomm w
end CrossedHom
end GeneralizedHamiltonian
end HamiltonianAlgebra

namespace GeneralizedHamiltonian
section Functors
attribute [local instance 100] LieRing.ofAssociativeRing
variable {R : Type u} {A : Type r} {ι : Type v} [CommRing R] [CommRing A] [Algebra R A]
  [Fintype ι] [DecidableEq ι] {D : ι ⊕ ι → Derivation R A A} (hcomm : ∀ p q, ⁅D p, D q⁆ = 0)

/-- Generalized Shen–Larsson bifunctor
`LieModCat.{u} R (sp ι R) × ARepCat.{u} (anchor hcomm) ⥤ ARepCat.{u} (anchor hcomm)`. -/
noncomputable def shenLarssonBifunctor :
    LieModCat.{u} R (_root_.LieAlgebra.Symplectic.sp ι R) ×
      LeibnizPair.ARepCat.{u} (anchor hcomm) ⥤ LeibnizPair.ARepCat.{u} (anchor hcomm) :=
  LeibnizPair.leibnizShenLarssonBifunctor (crossedHom hcomm)
/-- Definitional unfolding of `GeneralizedHamiltonian.shenLarssonBifunctor`. -/
theorem shenLarssonBifunctor_def :
    shenLarssonBifunctor hcomm = LeibnizPair.leibnizShenLarssonBifunctor (crossedHom hcomm) := rfl
@[simp, grind =] theorem shenLarssonBifunctor_obj
    (V : LieModCat.{u} R (_root_.LieAlgebra.Symplectic.sp ι R))
    (M : LeibnizPair.ARepCat.{u} (anchor hcomm)) :
    (shenLarssonBifunctor hcomm).obj (V, M) =
      LeibnizPair.ARepCat.of (M.rep.twist (crossedHom hcomm) V) := rfl

/-- Twisting endofunctor on `ARepCat.{u} (anchor hcomm)` for a fixed `sp ι R`-module `V`. -/
noncomputable def shenLarssonTwistingFunctor
    (V : LieModCat.{u} R (_root_.LieAlgebra.Symplectic.sp ι R)) :
    LeibnizPair.ARepCat.{u} (anchor hcomm) ⥤ LeibnizPair.ARepCat.{u} (anchor hcomm) :=
  LeibnizPair.leibnizShenLarssonTwistingFunctor (crossedHom hcomm) V
/-- Definitional unfolding of `GeneralizedHamiltonian.shenLarssonTwistingFunctor`. -/
theorem shenLarssonTwistingFunctor_def
    (V : LieModCat.{u} R (_root_.LieAlgebra.Symplectic.sp ι R)) :
    shenLarssonTwistingFunctor hcomm V =
      LeibnizPair.leibnizShenLarssonTwistingFunctor (crossedHom hcomm) V := rfl
@[simp, grind =] theorem shenLarssonTwistingFunctor_obj
    (V : LieModCat.{u} R (_root_.LieAlgebra.Symplectic.sp ι R))
    (M : LeibnizPair.ARepCat.{u} (anchor hcomm)) :
    (shenLarssonTwistingFunctor hcomm V).obj M =
      LeibnizPair.ARepCat.of (M.rep.twist (crossedHom hcomm) V) := rfl
end Functors

section NaturalFunctor
attribute [local instance 100] LieRing.ofAssociativeRing
variable {R A : Type u} {ι : Type v} [CommRing R] [CommRing A] [Algebra R A]
  [Fintype ι] [DecidableEq ι] {D : ι ⊕ ι → Derivation R A A} (hcomm : ∀ p q, ⁅D p, D q⁆ = 0)

/-- Natural Shen–Larsson functor
`LieModCat.{u} R (sp ι R) ⥤ ARepCat.{u} (anchor hcomm)`. -/
noncomputable def shenLarssonNaturalFunctor :
    LieModCat.{u} R (_root_.LieAlgebra.Symplectic.sp ι R) ⥤
      LeibnizPair.ARepCat.{u} (anchor hcomm) :=
  LeibnizPair.leibnizShenLarssonNaturalFunctor (crossedHom hcomm)
/-- Definitional unfolding of `GeneralizedHamiltonian.shenLarssonNaturalFunctor`. -/
theorem shenLarssonNaturalFunctor_def :
    shenLarssonNaturalFunctor hcomm =
      LeibnizPair.leibnizShenLarssonNaturalFunctor (crossedHom hcomm) := rfl
@[simp, grind =] theorem shenLarssonNaturalFunctor_obj
    (V : LieModCat.{u} R (_root_.LieAlgebra.Symplectic.sp ι R)) :
    (shenLarssonNaturalFunctor hcomm).obj V =
      LeibnizPair.ARepCat.of
        ((LeibnizPair.AdmissibleRep.natural (anchor hcomm)).twist (crossedHom hcomm) V) := rfl
end NaturalFunctor
end GeneralizedHamiltonian

/-! ### 3. `[Nontrivial R]` polynomial witnesses -/

section PolynomialWitnesses
attribute [local instance 100] LieRing.ofAssociativeRing

section TwoVarWitnesses
variable (R : Type*) [CommRing R] [Nontrivial R]

/-- Over `[Nontrivial R]`, `GeneralizedSpecial` on `MvPolynomial (Fin 2) R` is not closed under
multiplication by `MvPolynomial (Fin 2) R`. -/
theorem GeneralizedSpecial.mvPoly_not_closed_under_smul :
    ∃ (a : MvPolynomial (Fin 2) R) (w : GeneralizedWitt (mvPolyPderiv_comm R (Fin 2))),
      w ∈ GeneralizedSpecial (mvPolyPderiv_comm R (Fin 2)) ∧
        a • w ∉ GeneralizedSpecial (mvPolyPderiv_comm R (Fin 2)) := by
  refine ⟨MvPolynomial.X (0 : Fin 2), GeneralizedWitt.basisVec (0 : Fin 2), ?_, ?_⟩
  · simp [GeneralizedSpecial.mem_iff, GeneralizedWitt.divMap_apply]
  · simp [GeneralizedSpecial.mem_iff]

/-- Over `[Nontrivial R]`, `GeneralizedSpecial.crossedHom` on `MvPolynomial (Fin 2) R` is
nonzero. -/
theorem GeneralizedSpecial.mvPoly_crossedHom_ne_zero :
    GeneralizedSpecial.crossedHom (mvPolyPderiv_comm R (Fin 2)) ≠ 0 := by
  intro h0
  let w0 : GeneralizedWitt (mvPolyPderiv_comm R (Fin 2)) :=
    (MvPolynomial.X (R := R) (1 : Fin 2)) • GeneralizedWitt.basisVec (0 : Fin 2)
  have hw0 : w0 ∈ GeneralizedSpecial (mvPolyPderiv_comm R (Fin 2)) := by
    rw [GeneralizedSpecial.mem_iff, GeneralizedWitt.divMap_smul_basisVec]
    exact MvPolynomial.pderiv_X_of_ne (by decide)
  have h1 := congrArg (fun t ↦ tensorMatrixEntry (1 : Fin 2) (0 : Fin 2)
      (_root_.LieAlgebra.ExtendScalars.map (AlgHom.id R (MvPolynomial (Fin 2) R))
        (_root_.LieAlgebra.SpecialLinear.sl (Fin 2) R).incl t))
    (congrArg (fun H : _root_.LieAlgebra.CrossedHom _ ↦ H ⟨w0, hw0⟩) h0)
  rw [GeneralizedSpecial.extendScalars_incl_crossedHom, tensorMatrixEntry_crossedHom,
    _root_.LieAlgebra.CrossedHom.zero_apply, map_zero, map_zero] at h1
  simp [w0] at h1
end TwoVarWitnesses

section HamiltonianWitnesses
variable (R : Type*) [CommRing R] [Nontrivial R]

/-- Over `[Nontrivial R]`, `GeneralizedHamiltonian` on `MvPolynomial (Fin 1 ⊕ Fin 1) R` is
nontrivial. -/
theorem GeneralizedHamiltonian.mvPoly_ne_bot :
    GeneralizedHamiltonian (mvPolyPderiv_comm R (Fin 1 ⊕ Fin 1)) ≠ ⊥ := by
  intro hbot
  let w := GeneralizedWitt.hamiltonianMap (mvPolyPderiv_comm R (Fin 1 ⊕ Fin 1))
    (MvPolynomial.X (R := R) (.inl (0 : Fin 1)))
  have hw : w ∈ GeneralizedHamiltonian (mvPolyPderiv_comm R (Fin 1 ⊕ Fin 1)) := ⟨_, rfl⟩
  rw [hbot, LieSubalgebra.mem_bot] at hw
  have hc := congrArg (fun u : GeneralizedWitt (mvPolyPderiv_comm R (Fin 1 ⊕ Fin 1)) ↦
    u.coeff (.inr (0 : Fin 1))) hw
  simp [w] at hc

/-- Over `[Nontrivial R]`, `GeneralizedHamiltonian` on `MvPolynomial (Fin 1 ⊕ Fin 1) R` is not
closed under multiplication by `MvPolynomial (Fin 1 ⊕ Fin 1) R`. -/
theorem GeneralizedHamiltonian.mvPoly_not_closed_under_smul :
    ∃ (a : MvPolynomial (Fin 1 ⊕ Fin 1) R)
      (w : GeneralizedWitt (mvPolyPderiv_comm R (Fin 1 ⊕ Fin 1))),
      w ∈ GeneralizedHamiltonian (mvPolyPderiv_comm R (Fin 1 ⊕ Fin 1)) ∧
        a • w ∉ GeneralizedHamiltonian (mvPolyPderiv_comm R (Fin 1 ⊕ Fin 1)) := by
  let x : MvPolynomial (Fin 1 ⊕ Fin 1) R := MvPolynomial.X (.inl (0 : Fin 1))
  let y : MvPolynomial (Fin 1 ⊕ Fin 1) R := MvPolynomial.X (.inr (0 : Fin 1))
  let w := GeneralizedWitt.hamiltonianMap (mvPolyPderiv_comm R (Fin 1 ⊕ Fin 1)) x
  refine ⟨y, w, ⟨x, rfl⟩, fun hmem ↦ ?_⟩
  have hdiv : GeneralizedWitt.divMap (mvPolyPderiv_comm R (Fin 1 ⊕ Fin 1)) (y • w) = 0 :=
    GeneralizedHamiltonian.le_generalizedSpecial (mvPolyPderiv_comm R (Fin 1 ⊕ Fin 1)) hmem
  rw [GeneralizedWitt.divMap_smul, GeneralizedWitt.divMap_hamiltonianMap, mul_zero, zero_add,
    GeneralizedWitt.lie_base_hamiltonianMap, GeneralizedWitt.poissonBracket_def] at hdiv
  simp [x, y] at hdiv

/-- Over `[Nontrivial R]`, `GeneralizedHamiltonian.crossedHom` on
`MvPolynomial (Fin 1 ⊕ Fin 1) R` is nonzero. -/
theorem GeneralizedHamiltonian.mvPoly_crossedHom_ne_zero :
    GeneralizedHamiltonian.crossedHom (mvPolyPderiv_comm R (Fin 1 ⊕ Fin 1)) ≠ 0 := by
  intro h0
  let x : MvPolynomial (Fin 1 ⊕ Fin 1) R := MvPolynomial.X (.inl (0 : Fin 1))
  let y : MvPolynomial (Fin 1 ⊕ Fin 1) R := MvPolynomial.X (.inr (0 : Fin 1))
  let w0 := GeneralizedWitt.hamiltonianMap (mvPolyPderiv_comm R (Fin 1 ⊕ Fin 1)) (x * y)
  have hw0 : w0 ∈ GeneralizedHamiltonian (mvPolyPderiv_comm R (Fin 1 ⊕ Fin 1)) := ⟨x * y, rfl⟩
  have h1 := congrArg (fun t ↦ tensorMatrixEntry (.inr (0 : Fin 1)) (.inr (0 : Fin 1))
      (_root_.LieAlgebra.ExtendScalars.map (AlgHom.id R (MvPolynomial (Fin 1 ⊕ Fin 1) R))
        (_root_.LieAlgebra.Symplectic.sp (Fin 1) R).incl t))
    (congrArg (fun H : _root_.LieAlgebra.CrossedHom _ ↦ H ⟨w0, hw0⟩) h0)
  rw [GeneralizedHamiltonian.extendScalars_incl_crossedHom, tensorMatrixEntry_crossedHom,
    _root_.LieAlgebra.CrossedHom.zero_apply, map_zero, map_zero] at h1
  simp [w0, x, y] at h1
end HamiltonianWitnesses
end PolynomialWitnesses

end LieRinehartAlgebra
end Papers.arxiv_1908_02549

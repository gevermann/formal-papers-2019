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

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Papers.arxiv_1908_02549.GeneralizedWitt

/-!
# Toral Witt Lie–Rinehart Algebras and Shen–Larsson Functors

This module formalizes the Laurent polynomial algebra, toral Witt Lie–Rinehart algebra, matrix
crossed homomorphism, natural Shen–Larsson functor, and `{d_i}` vs `{∂_i}` comparison of Section 4.1
(ll. 1121–1160) and Remark 4.16(1)–(2) (ll. 1339–1344) of Y. Pei, Y. Sheng, R. Tang, and K. Zhao,
*Actions of monoidal categories and representations of Cartan type Lie algebras*
(`arXiv:1908.02549v3`), over arbitrary commutative rings `R` and any finite index type `ι`
(`[Fintype ι]`, specializing directly to `Fin n`):

1. **Multivariate Laurent polynomial algebra** (`LaurentPoly R ι := AddMonoidAlgebra R (ι → ℤ)`):
   monomials `laurentMonomial r`, coordinates `laurentCoord i`, inverses `laurentCoordInv i`, units
   `laurentCoordUnit i`, monomial `R`-span, and coordinate extensionality of `R`-derivations
   (`laurentDerivation_ext`, `laurentDerivation_eq_iff`).
2. **Partial and toral derivations** (`laurentPDeriv`, `toralDeriv`): partial derivations `∂_i`,
   toral derivations `d_i = x_i ∂_i`, monomial and coordinate action formulas, and pairwise
   commutativity `laurentPDeriv_comm` and `toralDeriv_comm`.
3. **Toral Witt Lie–Rinehart algebra** (`ToralWitt R ι`): base-preserving Lie–Rinehart algebra
   equivalences `toralWittEquivDer` and `partialWittEquivDer` onto
   `Derivation R (LaurentPoly R ι) (LaurentPoly R ι)` over every commutative ring `R`
   (Sec. 4.1, Rmk. 4.16(1)–(2)), together with monomial generators `toralWittGen r i`, spanning
   identity `span_toralWittGen`, and bracket formula `lie_toralWittGen`.
4. **Matrix crossed homomorphism and Shen–Larsson functor** (Lem. 4.1, Cor. 4.2, Rmk. 4.16(2)):
   `toralWittCrossedHom`, `toralWittCrossedHom_gen`, `toralWittNaturalFunctor`,
   `toralWittBifunctor`, `toralWittTwistingFunctor`, and transport non-coincidence
   `partialTransportedCrossedHom R ι ≠ toralWittCrossedHom R ι`.

All declarations in this module are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1908_02549.LaurentPoly`, `Papers.arxiv_1908_02549.laurentMonomial`,
  `Papers.arxiv_1908_02549.laurentCoord`, `Papers.arxiv_1908_02549.laurentCoordInv`,
  `Papers.arxiv_1908_02549.laurentCoordUnit`, `Papers.arxiv_1908_02549.laurentDerivation_eq_iff`
- `Papers.arxiv_1908_02549.laurentPDeriv`, `Papers.arxiv_1908_02549.toralDeriv`,
  `Papers.arxiv_1908_02549.laurentPDeriv_comm`, `Papers.arxiv_1908_02549.toralDeriv_comm`
- `Papers.arxiv_1908_02549.ToralWitt`, `Papers.arxiv_1908_02549.PartialWitt`,
  `Papers.arxiv_1908_02549.toralWittEquivDer`, `Papers.arxiv_1908_02549.partialWittEquivDer`,
  `Papers.arxiv_1908_02549.toralWittGen`, `Papers.arxiv_1908_02549.span_toralWittGen`,
  `Papers.arxiv_1908_02549.lie_toralWittGen`
- `Papers.arxiv_1908_02549.toralWittCrossedHom`,
  `Papers.arxiv_1908_02549.toralWittCrossedHom_gen`,
  `Papers.arxiv_1908_02549.toralWittNaturalFunctor`,
  `Papers.arxiv_1908_02549.toralWittBifunctor`,
  `Papers.arxiv_1908_02549.toralWittTwistingFunctor`,
  `Papers.arxiv_1908_02549.toralWittEquivPartialWitt`,
  `Papers.arxiv_1908_02549.partialTransportedCrossedHom`,
  `Papers.arxiv_1908_02549.partialTransportedCrossedHom_ne_toralWittCrossedHom`

## Source correspondence

- Toral Witt algebra `𝒲_n = Der(A_n)`, generators `x^r d_i`, and bracket (Sec. 4.1, ll. 1123–1134):
  `LaurentPoly`, `laurentPDeriv`, `toralDeriv`, `ToralWitt`, `toralWittEquivDer`, `toralWittGen`,
  `span_toralWittGen`, `lie_toralWittGen`.
- Lemma 4.1 (`\label{CH-W}`, ll. 1136–1145): `toralWittCrossedHom`, `toralWittCrossedHom_gen`.
- Corollary 4.2 (`\label{cor:trivialm}`, ll. 1149–1153): `toralWittNaturalFunctor`,
  `toralWittBifunctor`, `toralWittTwistingFunctor`.
- Remark 4.16(1)–(2) (ll. 1339–1344): `toralWittEquivDer`, `partialWittEquivDer`,
  `toralWittEquivPartialWitt`, `partialTransportedCrossedHom`,
  `partialTransportedCrossedHom_ne_toralWittCrossedHom`.
-/

@[expose] public section

namespace Papers.arxiv_1908_02549

universe r v w w₁ w₂

open CategoryTheory _root_.Papers.arxiv_1908_02549.LieRinehartAlgebra
open _root_.LieRinehartRing _root_.LieRinehartAlgebra _root_.LieAlgebra
open scoped TensorProduct _root_.LieRinehartAlgebra

/-! ### 1. Multivariate Laurent polynomial algebra `LaurentPoly R ι` -/

/-- Multivariate Laurent polynomial `R`-algebra `R[x_i^{±1} | i ∈ ι]`, realized canonically as the
additive group algebra `AddMonoidAlgebra R (ι → ℤ)` of the exponent lattice `ι → ℤ`. -/
abbrev LaurentPoly (R ι : Type*) [CommSemiring R] := AddMonoidAlgebra R (ι → ℤ)

section LaurentPolyAPI

section CommSemiring
variable {R ι : Type*} [CommSemiring R]

/-- Monomial `x^r` in `LaurentPoly R ι` for an exponent vector `r : ι → ℤ`. -/
noncomputable def laurentMonomial (r : ι → ℤ) : LaurentPoly R ι := AddMonoidAlgebra.single r 1

/-- Definitional unfolding of `laurentMonomial`. -/
theorem laurentMonomial_def (r : ι → ℤ) :
    laurentMonomial (R := R) r = AddMonoidAlgebra.single r 1 := rfl

/-- `i`-th Laurent coordinate `x_i` in `LaurentPoly R ι`. -/
noncomputable def laurentCoord (i : ι) : LaurentPoly R ι :=
  laurentMonomial ⇑(Finsupp.single i (1 : ℤ))

/-- `i`-th inverse Laurent coordinate `x_i⁻¹` in `LaurentPoly R ι`. -/
noncomputable def laurentCoordInv (i : ι) : LaurentPoly R ι :=
  laurentMonomial (-⇑(Finsupp.single i (1 : ℤ)))

@[simp, grind =] theorem laurentMonomial_zero : laurentMonomial (R := R) (0 : ι → ℤ) = 1 :=
  AddMonoidAlgebra.one_def.symm

@[simp, grind =] theorem laurentMonomial_add (r s : ι → ℤ) :
    laurentMonomial (R := R) (r + s) = laurentMonomial r * laurentMonomial s := by
  rw [laurentMonomial_def, laurentMonomial_def, laurentMonomial_def,
    AddMonoidAlgebra.single_mul_single, one_mul]

/-- Multiplying `laurentMonomial (r - s)` by `laurentMonomial s` recovers `laurentMonomial r`. -/
theorem laurentMonomial_sub (r s : ι → ℤ) :
    laurentMonomial (R := R) (r - s) * laurentMonomial s = laurentMonomial r := by
  rw [← laurentMonomial_add, sub_add_cancel]

/-- Every `AddMonoidAlgebra.single r c` equals `c • laurentMonomial r`. -/
theorem single_eq_smul_laurentMonomial (r : ι → ℤ) (c : R) :
    (AddMonoidAlgebra.single r c : LaurentPoly R ι) = c • laurentMonomial r := by
  rw [laurentMonomial_def, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]

@[simp, grind =] theorem coeff_laurentMonomial_self (r : ι → ℤ) :
    (laurentMonomial (R := R) r).coeff r = 1 := by
  rw [laurentMonomial_def, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]

/-- Off-diagonal Laurent coefficients of `laurentMonomial r` vanish. -/
theorem coeff_laurentMonomial_of_ne {r s : ι → ℤ} (h : r ≠ s) :
    (laurentMonomial (R := R) r).coeff s = 0 := by
  rw [laurentMonomial_def, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne h.symm]

/-- Over `[Nontrivial R]`, every Laurent monomial `laurentMonomial r` is nonzero. -/
theorem laurentMonomial_ne_zero [Nontrivial R] (r : ι → ℤ) :
    laurentMonomial (R := R) r ≠ 0 :=
  AddMonoidAlgebra.single_ne_zero.mpr one_ne_zero

/-- Expression of `laurentCoord i` as `laurentMonomial (Pi.single i 1)`. -/
theorem laurentCoord_eq_monomial_single [DecidableEq ι] (i : ι) :
    laurentCoord (R := R) i = laurentMonomial (Pi.single i 1) := by
  unfold laurentCoord; congr 1; ext j; simp [Finsupp.single_apply, Pi.single_apply, eq_comm]

/-- Expression of `laurentCoordInv i` as `laurentMonomial (-Pi.single i 1)`. -/
theorem laurentCoordInv_eq_monomial_neg_single [DecidableEq ι] (i : ι) :
    laurentCoordInv (R := R) i = laurentMonomial (-Pi.single i 1) := by
  unfold laurentCoordInv; congr 2; ext j; simp [Finsupp.single_apply, Pi.single_apply, eq_comm]

@[simp, grind =] theorem laurentCoord_mul_inv (i : ι) :
    laurentCoord (R := R) i * laurentCoordInv i = 1 := by
  rw [laurentCoord, laurentCoordInv, ← laurentMonomial_add, add_neg_cancel, laurentMonomial_zero]

@[simp, grind =] theorem inv_mul_laurentCoord (i : ι) :
    laurentCoordInv (R := R) i * laurentCoord i = 1 := by
  rw [mul_comm, laurentCoord_mul_inv]

/-- Invertible unit `x_i ∈ (LaurentPoly R ι)ˣ` with inverse `laurentCoordInv i`. -/
noncomputable def laurentCoordUnit (i : ι) : (LaurentPoly R ι)ˣ :=
  ⟨laurentCoord i, laurentCoordInv i, laurentCoord_mul_inv i, inv_mul_laurentCoord i⟩

@[simp, grind =] theorem val_laurentCoordUnit (i : ι) :
    ((laurentCoordUnit (R := R) i : (LaurentPoly R ι)ˣ) : LaurentPoly R ι) = laurentCoord i := rfl

@[simp, grind =] theorem val_laurentCoordUnit_inv (i : ι) :
    (((laurentCoordUnit (R := R) i)⁻¹ : (LaurentPoly R ι)ˣ) : LaurentPoly R ι) =
      laurentCoordInv i := rfl

/-- Integer powers of `laurentCoordUnit i` equal monomials `laurentMonomial (n • e_i)`. -/
theorem val_laurentCoordUnit_zpow (i : ι) (n : ℤ) :
    ((laurentCoordUnit (R := R) i ^ n : (LaurentPoly R ι)ˣ) : LaurentPoly R ι) =
      laurentMonomial (n • ⇑(Finsupp.single i (1 : ℤ))) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, Units.val_mul, ih, val_laurentCoordUnit, laurentCoord, ← laurentMonomial_add,
      add_smul, one_smul]
  | pred k ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Units.val_mul, ih, val_laurentCoordUnit_inv,
      laurentCoordInv, ← laurentMonomial_add, add_smul, neg_one_smul]

/-- Monomials `x^r` span `LaurentPoly R ι` as an `R`-module. -/
theorem span_laurentMonomial :
    Submodule.span R (Set.range (laurentMonomial (R := R) (ι := ι))) = ⊤ := by
  rw [eq_top_iff]
  intro f _
  refine AddMonoidAlgebra.induction_linear f (zero_mem _) (fun _ _ hf hg ↦ add_mem hf hg)
    fun r c ↦ ?_
  rw [single_eq_smul_laurentMonomial]
  exact Submodule.smul_mem _ c (Submodule.subset_span ⟨r, rfl⟩)

/-- Over finite `ι`, every monomial factors as `∏ i, x_i^{r_i}`. -/
theorem laurentMonomial_eq_prod_zpow [Fintype ι] (r : ι → ℤ) :
    laurentMonomial (R := R) r =
      ∏ i : ι, ((laurentCoordUnit (R := R) i ^ (r i) : (LaurentPoly R ι)ˣ) : LaurentPoly R ι) := by
  have hr : r = ∑ i : ι, r i • ⇑(Finsupp.single i (1 : ℤ)) := by
    classical
    ext j; simp [Finset.sum_apply, Finsupp.single_apply]
  conv_lhs => rw [hr]
  simp_rw [val_laurentCoordUnit_zpow]
  classical
  have hprod : ∀ s : Finset ι,
      laurentMonomial (R := R) (∑ i ∈ s, r i • ⇑(Finsupp.single i (1 : ℤ))) =
        ∏ i ∈ s, laurentMonomial (R := R) (r i • ⇑(Finsupp.single i (1 : ℤ))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, laurentMonomial_add, ih]
  exact hprod Finset.univ

/-- `LaurentPoly R ι` is generated as an `R`-algebra by the coordinates `x_i` and `x_i⁻¹`. -/
theorem adjoin_laurentCoord_inv_eq_top [Finite ι] :
    Algebra.adjoin R
      (Set.range (laurentCoord (R := R) (ι := ι)) ∪
        Set.range (laurentCoordInv (R := R) (ι := ι))) = ⊤ := by
  cases nonempty_fintype ι
  rw [eq_top_iff]
  intro f _
  refine AddMonoidAlgebra.induction_linear f (zero_mem _) (fun _ _ hf hg ↦ add_mem hf hg)
    fun r c ↦ ?_
  rw [single_eq_smul_laurentMonomial]
  refine Subalgebra.smul_mem _ ?_ c
  rw [laurentMonomial_eq_prod_zpow]
  refine prod_mem fun i _ ↦ ?_
  induction r i using Int.induction_on with
  | zero => simp [one_mem]
  | succ k ih =>
    rw [zpow_add_one, Units.val_mul, val_laurentCoordUnit]
    exact mul_mem ih (Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩))
  | pred k ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Units.val_mul, val_laurentCoordUnit_inv]
    exact mul_mem ih (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))
end CommSemiring

section DerivationUniqueness
variable {R ι : Type*} [CommRing R]

private lemma deriv_unit_inv {A : Type*} [CommRing A] [Algebra R A] (D : Derivation R A A)
    (u : Aˣ) : D ((u⁻¹ : Aˣ) : A) = -((u⁻¹ : Aˣ) : A) * ((u⁻¹ : Aˣ) : A) * D (u : A) := by
  have h1 : D ((u : A) * ((u⁻¹ : Aˣ) : A)) = 0 := by
    rw [Units.mul_inv, Derivation.map_one_eq_zero]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1
  have h2 := congrArg (((u⁻¹ : Aˣ) : A) * ·) h1
  simp only [mul_zero, mul_add, ← mul_assoc, Units.inv_mul, one_mul] at h2
  rw [neg_mul, neg_mul]
  exact eq_neg_of_add_eq_zero_left h2

/-- Two `R`-derivations of `LaurentPoly R ι` (for finite `ι`) coincide if they agree on every
coordinate `laurentCoord i`. -/
theorem laurentDerivation_ext [Finite ι]
    {D₁ D₂ : Derivation R (LaurentPoly R ι) (LaurentPoly R ι)}
    (h : ∀ i : ι, D₁ (laurentCoord i) = D₂ (laurentCoord i)) : D₁ = D₂ := by
  refine Derivation.ext fun f ↦ ?_
  let S : Subalgebra R (LaurentPoly R ι) :=
    { carrier := { g | D₁ g = D₂ g }
      mul_mem' := fun {a b} ha hb ↦ by
        have ha' : D₁ a = D₂ a := ha
        have hb' : D₁ b = D₂ b := hb
        change D₁ (a * b) = D₂ (a * b)
        rw [Derivation.leibniz, Derivation.leibniz, ha', hb']
      one_mem' := by change D₁ 1 = D₂ 1; simp
      add_mem' := fun {a b} ha hb ↦ by change D₁ (a + b) = D₂ (a + b); rw [map_add, map_add, ha, hb]
      zero_mem' := by change D₁ 0 = D₂ 0; simp
      algebraMap_mem' := fun c ↦ by
        change D₁ (algebraMap R (LaurentPoly R ι) c) = D₂ (algebraMap R (LaurentPoly R ι) c)
        rw [Derivation.map_algebraMap, Derivation.map_algebraMap] }
  have hle : Algebra.adjoin R
      (Set.range (laurentCoord (R := R) (ι := ι)) ∪
        Set.range (laurentCoordInv (R := R) (ι := ι))) ≤ S := by
    rw [Algebra.adjoin_le_iff]
    rintro g (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact h i
    · change D₁ (((laurentCoordUnit i)⁻¹ : (LaurentPoly R ι)ˣ) : LaurentPoly R ι) =
        D₂ (((laurentCoordUnit i)⁻¹ : (LaurentPoly R ι)ˣ) : LaurentPoly R ι)
      rw [deriv_unit_inv D₁, deriv_unit_inv D₂, val_laurentCoordUnit, h i]
  rw [adjoin_laurentCoord_inv_eq_top] at hle
  exact hle (Algebra.mem_top (x := f))

/-- Two `R`-derivations of `LaurentPoly R ι` are equal iff they agree on all coordinates `x_i`. -/
theorem laurentDerivation_eq_iff [Finite ι]
    (D₁ D₂ : Derivation R (LaurentPoly R ι) (LaurentPoly R ι)) :
    D₁ = D₂ ↔ ∀ i : ι, D₁ (laurentCoord i) = D₂ (laurentCoord i) :=
  ⟨fun h i ↦ by rw [h], laurentDerivation_ext⟩

end DerivationUniqueness
end LaurentPolyAPI

/-! ### 2. Partial derivations `laurentPDeriv` and toral derivations `toralDeriv` -/

section Derivations
variable {R ι : Type*} [CommRing R]

/-- Partial derivation `∂_i` on `LaurentPoly R ι` sending `x^r ↦ r_i x^{r - e_i}`. -/
noncomputable def laurentPDeriv (i : ι) :
    Derivation R (LaurentPoly R ι) (LaurentPoly R ι) :=
  let coeffLM : LaurentPoly R ι →ₗ[R] ((ι → ℤ) →₀ R) :=
    { toFun := AddMonoidAlgebra.coeff
      map_add' := AddMonoidAlgebra.coeff_add
      map_smul' := fun c f ↦ AddMonoidAlgebra.coeff_smul c f }
  let L : LaurentPoly R ι →ₗ[R] LaurentPoly R ι :=
    (Finsupp.lsum R fun r : ι → ℤ ↦
      r i • (AddMonoidAlgebra.lsingle (R := R) (r - ⇑(Finsupp.single i (1 : ℤ))) :
        R →ₗ[R] LaurentPoly R ι)).comp coeffLM
  have hsingle : ∀ (r : ι → ℤ) (c : R), L (AddMonoidAlgebra.single r c) =
      (r i : R) • AddMonoidAlgebra.single (r - ⇑(Finsupp.single i (1 : ℤ))) c := fun r c ↦ by
    change (Finsupp.lsum R fun r : ι → ℤ ↦
        r i • (AddMonoidAlgebra.lsingle (R := R) (r - ⇑(Finsupp.single i (1 : ℤ))) :
          R →ₗ[R] LaurentPoly R ι))
      (AddMonoidAlgebra.single r c).coeff = _
    rw [AddMonoidAlgebra.coeff_single, Finsupp.lsum_single, LinearMap.smul_apply,
      AddMonoidAlgebra.lsingle_apply, Int.cast_smul_eq_zsmul]
  { __ := L
    map_one_eq_zero' := by
      change L (AddMonoidAlgebra.single 0 1) = 0
      rw [hsingle]; simp
    leibniz' := fun f g ↦ by
      refine AddMonoidAlgebra.induction_linear f (by simp)
        (fun f₁ f₂ ih₁ ih₂ ↦ by
          simp only [add_mul, map_add, ih₁, ih₂, add_smul, smul_add]; abel) fun r a ↦ ?_
      refine AddMonoidAlgebra.induction_linear g (by simp)
        (fun g₁ g₂ ih₁ ih₂ ↦ by
          simp only [mul_add, map_add, ih₁, ih₂, add_smul, smul_add]; abel) fun s b ↦ ?_
      change L (AddMonoidAlgebra.single r a * AddMonoidAlgebra.single s b) =
        AddMonoidAlgebra.single r a * L (AddMonoidAlgebra.single s b) +
          AddMonoidAlgebra.single s b * L (AddMonoidAlgebra.single r a)
      rw [AddMonoidAlgebra.single_mul_single, hsingle, hsingle, hsingle,
        mul_smul_comm, mul_smul_comm,
        AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single]
      have h1 : r + (s - ⇑(Finsupp.single i (1 : ℤ))) = r + s - ⇑(Finsupp.single i (1 : ℤ)) := by
        abel
      have h2 : s + (r - ⇑(Finsupp.single i (1 : ℤ))) = r + s - ⇑(Finsupp.single i (1 : ℤ)) := by
        abel
      rw [h1, h2, mul_comm b a, ← add_smul]
      congr 1; simp [Pi.add_apply, add_comm] }

/-- Toral derivation `d_i = x_i ∂_i` on `LaurentPoly R ι`. -/
noncomputable def toralDeriv (i : ι) :
    Derivation R (LaurentPoly R ι) (LaurentPoly R ι) :=
  laurentCoord (R := R) i • laurentPDeriv i

/-- Definitional unfolding `toralDeriv i = laurentCoord i • laurentPDeriv i`. -/
theorem toralDeriv_def (i : ι) :
    toralDeriv (R := R) i = laurentCoord (R := R) i • laurentPDeriv i := rfl

/-- Action of `laurentPDeriv i` on `AddMonoidAlgebra.single r c`. -/
theorem laurentPDeriv_single (i : ι) (r : ι → ℤ) (c : R) :
    laurentPDeriv (R := R) i (AddMonoidAlgebra.single r c) =
      (r i : R) • AddMonoidAlgebra.single (r - ⇑(Finsupp.single i (1 : ℤ))) c := by
  change (Finsupp.lsum R fun r : ι → ℤ ↦
      r i • (AddMonoidAlgebra.lsingle (R := R) (r - ⇑(Finsupp.single i (1 : ℤ))) :
        R →ₗ[R] LaurentPoly R ι))
    (AddMonoidAlgebra.single r c).coeff = _
  rw [AddMonoidAlgebra.coeff_single, Finsupp.lsum_single, LinearMap.smul_apply,
    AddMonoidAlgebra.lsingle_apply, Int.cast_smul_eq_zsmul]

@[simp, grind =] theorem laurentPDeriv_monomial (i : ι) (r : ι → ℤ) :
    laurentPDeriv (R := R) i (laurentMonomial r) =
      (r i : R) • laurentMonomial (r - ⇑(Finsupp.single i (1 : ℤ))) :=
  laurentPDeriv_single i r 1

/-- Action of `laurentPDeriv i` on `laurentMonomial r` written with `Pi.single i 1`. -/
theorem laurentPDeriv_monomial_single [DecidableEq ι] (i : ι) (r : ι → ℤ) :
    laurentPDeriv (R := R) i (laurentMonomial r) =
      (r i : R) • laurentMonomial (r - Pi.single i 1) := by
  rw [laurentPDeriv_monomial]
  congr 2; ext j; simp [Finsupp.single_apply, Pi.single_apply, eq_comm]

@[simp, grind =] theorem toralDeriv_single (i : ι) (r : ι → ℤ) (c : R) :
    toralDeriv (R := R) i (AddMonoidAlgebra.single r c) =
      (r i : R) • AddMonoidAlgebra.single r c := by
  rw [toralDeriv_def, smul_apply, smul_eq_mul, laurentPDeriv_single, mul_smul_comm,
    laurentCoord, laurentMonomial_def, AddMonoidAlgebra.single_mul_single, one_mul, add_sub_cancel]

@[simp, grind =] theorem toralDeriv_monomial (i : ι) (r : ι → ℤ) :
    toralDeriv (R := R) i (laurentMonomial r) = (r i : R) • laurentMonomial r :=
  toralDeriv_single i r 1

@[simp, grind =] theorem laurentPDeriv_coord [DecidableEq ι] (i j : ι) :
    laurentPDeriv (R := R) i (laurentCoord j) = if j = i then 1 else 0 := by
  rw [laurentCoord, laurentPDeriv_monomial]
  by_cases hji : j = i
  · subst hji; simp
  · have h0 : (Finsupp.single j (1 : ℤ)) i = 0 := Finsupp.single_eq_of_ne (Ne.symm hji)
    simp [hji, h0]

@[simp, grind =] theorem toralDeriv_coord [DecidableEq ι] (i j : ι) :
    toralDeriv (R := R) i (laurentCoord j) = if j = i then laurentCoord i else 0 := by
  rw [toralDeriv_def, smul_apply, smul_eq_mul, laurentPDeriv_coord]
  by_cases hji : j = i <;> simp [hji]

end Derivations

/-- Partial derivations `laurentPDeriv i` and `laurentPDeriv j` commute on `LaurentPoly R ι`. -/
theorem laurentPDeriv_comm (R ι : Type*) [CommRing R] (i j : ι) :
    ⁅laurentPDeriv (R := R) i, laurentPDeriv (R := R) j⁆ = 0 := by
  classical
  refine Derivation.ext fun f ↦ ?_
  rw [Derivation.commutator_apply, zero_apply, sub_eq_zero]
  refine AddMonoidAlgebra.induction_linear f (by simp)
    (fun f₁ f₂ ih₁ ih₂ ↦ by simp only [map_add, ih₁, ih₂]) fun r c ↦ ?_
  change laurentPDeriv i (laurentPDeriv j (AddMonoidAlgebra.single r c)) =
    laurentPDeriv j (laurentPDeriv i (AddMonoidAlgebra.single r c))
  by_cases hij : i = j
  · subst hij; rfl
  · rw [laurentPDeriv_single, Derivation.map_smul, laurentPDeriv_single,
      laurentPDeriv_single, Derivation.map_smul, laurentPDeriv_single]
    have hsub : r - ⇑(Finsupp.single j (1 : ℤ)) - ⇑(Finsupp.single i (1 : ℤ)) =
        r - ⇑(Finsupp.single i (1 : ℤ)) - ⇑(Finsupp.single j (1 : ℤ)) := by abel
    have h1 : (Finsupp.single j (1 : ℤ)) i = 0 := Finsupp.single_eq_of_ne hij
    have h2 : (Finsupp.single i (1 : ℤ)) j = 0 := Finsupp.single_eq_of_ne (Ne.symm hij)
    rw [hsub, smul_comm ((r j : R))]
    simp [Pi.sub_apply, h1, h2]

/-- Toral derivations `toralDeriv i` and `toralDeriv j` commute on `LaurentPoly R ι`. -/
theorem toralDeriv_comm (R ι : Type*) [CommRing R] (i j : ι) :
    ⁅toralDeriv (R := R) i, toralDeriv (R := R) j⁆ = 0 := by
  refine Derivation.ext fun f ↦ ?_
  rw [Derivation.commutator_apply, zero_apply, sub_eq_zero]
  refine AddMonoidAlgebra.induction_linear f (by simp)
    (fun f₁ f₂ ih₁ ih₂ ↦ by simp only [map_add, ih₁, ih₂]) fun r c ↦ ?_
  change toralDeriv i (toralDeriv j (AddMonoidAlgebra.single r c)) =
    toralDeriv j (toralDeriv i (AddMonoidAlgebra.single r c))
  simp only [toralDeriv_single, Derivation.map_smul, smul_comm ((r j : R))]

/-! ### 3. Toral Witt algebra `ToralWitt`, `Der(A_ι)` equivalences, and monomial generators -/

/-- Toral Witt Lie–Rinehart algebra `𝒲_ι = 𝒲_ι(A_ι, {d_i})` associated to the commuting toral
derivations `d_i = x_i ∂_i` on `LaurentPoly R ι`. -/
abbrev ToralWitt (R ι : Type*) [CommRing R] :=
  LieRinehartAlgebra.GeneralizedWitt (toralDeriv_comm R ι)

/-- Partial-derivation Witt Lie–Rinehart algebra `𝒲_ι(A_ι, {∂_i})` associated to the commuting
partial derivations `∂_i` on `LaurentPoly R ι`. -/
abbrev PartialWitt (R ι : Type*) [CommRing R] :=
  LieRinehartAlgebra.GeneralizedWitt (laurentPDeriv_comm R ι)

section WittStructure
variable {R ι : Type*} [CommRing R]

section EquivDer
variable [Fintype ι]

/-- Anchor action of `w : ToralWitt R ι` on the `j`-th coordinate `laurentCoord j`. -/
theorem anchor_toralWitt_coord (w : ToralWitt R ι) (j : ι) :
    ⁅w, laurentCoord (R := R) j⁆ = w.coeff j * laurentCoord j := by
  classical
  rw [GeneralizedWitt.lie_base_apply, Finset.sum_eq_single j]
  · simp [toralDeriv_coord]
  · intro i _ hij; simp [toralDeriv_coord, hij.symm]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

/-- Anchor action of `w : PartialWitt R ι` on the `j`-th coordinate `laurentCoord j`. -/
theorem anchor_partialWitt_coord (w : PartialWitt R ι) (j : ι) :
    ⁅w, laurentCoord (R := R) j⁆ = w.coeff j := by
  classical
  rw [GeneralizedWitt.lie_base_apply, Finset.sum_eq_single j]
  · simp [laurentPDeriv_coord]
  · intro i _ hij; simp [laurentPDeriv_coord, hij.symm]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

/-- Canonical base-preserving Lie–Rinehart equivalence
`ToralWitt R ι ≃ₗ⁅AlgEquiv.refl⁆ Derivation R (LaurentPoly R ι) (LaurentPoly R ι)` identifying
`𝒲_ι` with `Der_R(A_ι)` via the anchor map and inverse `D ↦ (x_i⁻¹ * D x_i)_i`. -/
noncomputable def toralWittEquivDer :
    ToralWitt R ι ≃ₗ⁅(AlgEquiv.refl : LaurentPoly R ι ≃ₐ[R] LaurentPoly R ι)⁆
      Derivation R (LaurentPoly R ι) (LaurentPoly R ι) :=
  let fromDer : Derivation R (LaurentPoly R ι) (LaurentPoly R ι) → ToralWitt R ι :=
    fun D ↦ ⟨fun i ↦ laurentCoordInv i * D (laurentCoord i)⟩
  have hleft : Function.LeftInverse fromDer
      (_root_.LieRinehartAlgebra.anchor R (LaurentPoly R ι) (ToralWitt R ι)) := fun w ↦ by
    refine GeneralizedWitt.ext (funext fun j ↦ ?_)
    change laurentCoordInv j * ⁅w, laurentCoord j⁆ = w.coeff j
    rw [anchor_toralWitt_coord, mul_left_comm, inv_mul_laurentCoord, mul_one]
  have hright : Function.RightInverse fromDer
      (_root_.LieRinehartAlgebra.anchor R (LaurentPoly R ι) (ToralWitt R ι)) := fun D ↦ by
    refine laurentDerivation_ext fun j ↦ ?_
    change ⁅fromDer D, laurentCoord j⁆ = D (laurentCoord j)
    rw [anchor_toralWitt_coord, mul_assoc, mul_comm (D (laurentCoord j)), ← mul_assoc,
      inv_mul_laurentCoord, one_mul]
  _root_.LieRinehartAlgebra.Equiv.ofBijective
    (_root_.LieRinehartAlgebra.anchor R (LaurentPoly R ι) (ToralWitt R ι))
    ⟨hleft.injective, hright.surjective⟩

@[simp, grind =] theorem toralWittEquivDer_apply (w : ToralWitt R ι) (f : LaurentPoly R ι) :
    toralWittEquivDer w f = ⁅w, f⁆ := rfl

@[simp, grind =] theorem coeff_toralWittEquivDer_symm
    (D : Derivation R (LaurentPoly R ι) (LaurentPoly R ι)) (i : ι) :
    ((toralWittEquivDer (R := R) (ι := ι)).symm D).coeff i =
      laurentCoordInv i * D (laurentCoord i) := by
  have h := congrArg (fun u : Derivation R (LaurentPoly R ι) (LaurentPoly R ι) ↦
      u (laurentCoord i))
    ((toralWittEquivDer (R := R) (ι := ι)).apply_symm_apply D)
  change ⁅(toralWittEquivDer (R := R) (ι := ι)).symm D, laurentCoord i⁆ = D (laurentCoord i) at h
  rw [anchor_toralWitt_coord] at h
  rw [← h, mul_left_comm, inv_mul_laurentCoord, mul_one]

/-- Canonical base-preserving Lie–Rinehart equivalence
`PartialWitt R ι ≃ₗ⁅AlgEquiv.refl⁆ Derivation R (LaurentPoly R ι) (LaurentPoly R ι)` identifying
`𝒲_ι(A_ι, {∂_i})` with `Der_R(A_ι)` via the anchor map and inverse `D ↦ (D x_i)_i`. -/
noncomputable def partialWittEquivDer :
    PartialWitt R ι ≃ₗ⁅(AlgEquiv.refl : LaurentPoly R ι ≃ₐ[R] LaurentPoly R ι)⁆
      Derivation R (LaurentPoly R ι) (LaurentPoly R ι) :=
  let fromDer : Derivation R (LaurentPoly R ι) (LaurentPoly R ι) → PartialWitt R ι :=
    fun D ↦ ⟨fun i ↦ D (laurentCoord i)⟩
  have hleft : Function.LeftInverse fromDer
      (_root_.LieRinehartAlgebra.anchor R (LaurentPoly R ι) (PartialWitt R ι)) := fun w ↦
    GeneralizedWitt.ext (funext fun j ↦ anchor_partialWitt_coord w j)
  have hright : Function.RightInverse fromDer
      (_root_.LieRinehartAlgebra.anchor R (LaurentPoly R ι) (PartialWitt R ι)) := fun D ↦
    laurentDerivation_ext fun j ↦ anchor_partialWitt_coord (fromDer D) j
  _root_.LieRinehartAlgebra.Equiv.ofBijective
    (_root_.LieRinehartAlgebra.anchor R (LaurentPoly R ι) (PartialWitt R ι))
    ⟨hleft.injective, hright.surjective⟩

@[simp, grind =] theorem partialWittEquivDer_apply (w : PartialWitt R ι) (f : LaurentPoly R ι) :
    partialWittEquivDer w f = ⁅w, f⁆ := rfl

@[simp, grind =] theorem coeff_partialWittEquivDer_symm
    (D : Derivation R (LaurentPoly R ι) (LaurentPoly R ι)) (i : ι) :
    ((partialWittEquivDer (R := R) (ι := ι)).symm D).coeff i = D (laurentCoord i) := by
  have h := congrArg (fun u : Derivation R (LaurentPoly R ι) (LaurentPoly R ι) ↦
      u (laurentCoord i))
    ((partialWittEquivDer (R := R) (ι := ι)).apply_symm_apply D)
  exact (anchor_partialWitt_coord _ i).symm.trans h

/-- Under `toralWittEquivDer`, `x_i⁻¹ • basisVec i` maps to the partial derivation `∂_i`. -/
@[grind =] theorem toralWittEquivDer_inv_smul_basisVec [DecidableEq ι] (i : ι) :
    toralWittEquivDer (laurentCoordInv (R := R) i •
      GeneralizedWitt.basisVec (hcomm := toralDeriv_comm R ι) i) = laurentPDeriv i := by
  refine Derivation.ext fun f ↦ ?_
  rw [toralWittEquivDer_apply, GeneralizedWitt.lie_apply_smul_basisVec, toralDeriv_def,
    smul_apply, smul_eq_mul, ← mul_assoc, inv_mul_laurentCoord, one_mul]
end EquivDer

section Generators
variable [DecidableEq ι]

/-- Monomial generator `x^r d_i = laurentMonomial r • basisVec i` in `ToralWitt R ι`. -/
noncomputable def toralWittGen (r : ι → ℤ) (i : ι) : ToralWitt R ι :=
  laurentMonomial (R := R) r • GeneralizedWitt.basisVec i

/-- Definitional unfolding of `toralWittGen`. -/
theorem toralWittGen_def (r : ι → ℤ) (i : ι) :
    toralWittGen (R := R) r i = laurentMonomial (R := R) r • GeneralizedWitt.basisVec i := rfl

@[simp, grind =] theorem toralWittGen_zero (i : ι) :
    toralWittGen (R := R) (0 : ι → ℤ) i = GeneralizedWitt.basisVec i := by
  rw [toralWittGen_def, laurentMonomial_zero, one_smul]

@[grind =] theorem coeff_toralWittGen (r : ι → ℤ) (i j : ι) :
    (toralWittGen (R := R) r i).coeff j = if j = i then laurentMonomial r else 0 :=
  GeneralizedWitt.coeff_smul_basisVec (laurentMonomial r) i j

/-- `ToralWitt R ι` is spanned over `R` by `{ x^r d_i | r : ι → ℤ, i : ι }`. -/
theorem span_toralWittGen [Finite ι] :
    Submodule.span R { toralWittGen (R := R) r i | (r : ι → ℤ) (i : ι) } = ⊤ := by
  cases nonempty_fintype ι
  rw [eq_top_iff]
  intro w _
  rw [GeneralizedWitt.eq_sum_smul_basisVec w]
  refine sum_mem fun i _ ↦ ?_
  refine AddMonoidAlgebra.induction_linear (w.coeff i)
    (by simp [zero_mem])
    (fun f g hf hg ↦ by rw [add_smul]; exact add_mem hf hg)
    fun r c ↦ ?_
  rw [single_eq_smul_laurentMonomial, smul_assoc, ← toralWittGen_def]
  exact Submodule.smul_mem _ c (Submodule.subset_span ⟨r, i, rfl⟩)

/-- Lie bracket `[x^r d_i, x^s d_j] = s_i • x^{r + s} d_j - r_j • x^{r + s} d_i` in `ToralWitt`. -/
@[simp, grind =] theorem lie_toralWittGen [Fintype ι] (r s : ι → ℤ) (i j : ι) :
    ⁅toralWittGen (R := R) r i, toralWittGen (R := R) s j⁆ =
      s i • toralWittGen (r + s) j - r j • toralWittGen (r + s) i := by
  rw [toralWittGen_def, toralWittGen_def, GeneralizedWitt.lie_smul_basisVec, toralDeriv_monomial,
    toralDeriv_monomial, mul_smul_comm, mul_smul_comm, ← laurentMonomial_add,
    ← laurentMonomial_add, add_comm s r, smul_assoc, smul_assoc, ← toralWittGen_def,
    ← toralWittGen_def, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
end Generators
end WittStructure

/-! ### 4. Matrix crossed homomorphism, Shen–Larsson functor, and Remark 4.16(1)–(2) -/

section CrossedHomAndNaturalFunctor
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Matrix-valued crossed homomorphism `H : ToralWitt R ι → LaurentPoly R ι ⊗[R] Matrix ι ι R`. -/
noncomputable def toralWittCrossedHom (R ι : Type*) [CommRing R] [Fintype ι] [DecidableEq ι] :
    _root_.LieAlgebra.CrossedHom
      (scalarLieAction R (LaurentPoly R ι) (ToralWitt R ι) (Matrix ι ι R)).toLieHom :=
  GeneralizedWitt.crossedHom (toralDeriv_comm R ι)

/-- Definitional unfolding of `toralWittCrossedHom`. -/
theorem toralWittCrossedHom_def (R ι : Type*) [CommRing R] [Fintype ι] [DecidableEq ι] :
    toralWittCrossedHom R ι = GeneralizedWitt.crossedHom (toralDeriv_comm R ι) := rfl

/-- Monomial formula `H(x^r d_j) = ∑ i, (r_i x^r) ⊗ₜ E_{ij}` for `toralWittCrossedHom`. -/
@[simp, grind =] theorem toralWittCrossedHom_gen {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] (r : ι → ℤ) (j : ι) :
    toralWittCrossedHom R ι (toralWittGen r j) =
      ∑ i : ι, ((r i : R) • laurentMonomial r) ⊗ₜ[R] Matrix.single i j (1 : R) := by
  rw [toralWittCrossedHom_def, toralWittGen_def, GeneralizedWitt.crossedHom_smul_basisVec]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [toralDeriv_monomial]

section Functors
variable (R : Type r) (ι : Type v) [CommRing R] [Fintype ι] [DecidableEq ι]

/-- Generalized Shen–Larsson bifunctor on `LieModCat (Matrix ι ι R) × WRepCat (ToralWitt R ι)`. -/
noncomputable def toralWittBifunctor :
    LieModCat.{w₁} R (Matrix ι ι R) ×
      WRepCat.{max w₁ w₂} R (LaurentPoly R ι) (ToralWitt R ι) ⥤
        WRepCat.{max w₁ w₂} R (LaurentPoly R ι) (ToralWitt R ι) :=
  GeneralizedWitt.shenLarssonBifunctor (toralDeriv_comm R ι)

/-- Shen–Larsson natural functor `F_H^{A_ι} : LieModCat R (Matrix ι ι R) ⥤ WRepCat (ToralWitt)`. -/
noncomputable def toralWittNaturalFunctor :
    LieModCat.{w} R (Matrix ι ι R) ⥤
      WRepCat.{max w r v} R (LaurentPoly R ι) (ToralWitt R ι) :=
  GeneralizedWitt.shenLarssonNaturalFunctor (toralDeriv_comm R ι)

/-- Definitional unfolding of `toralWittNaturalFunctor`. -/
theorem toralWittNaturalFunctor_def :
    toralWittNaturalFunctor.{r, v, w} R ι =
      GeneralizedWitt.shenLarssonNaturalFunctor (toralDeriv_comm R ι) := rfl

@[simp, grind =] theorem toralWittNaturalFunctor_obj (V : LieModCat.{w} R (Matrix ι ι R)) :
    (toralWittNaturalFunctor.{r, v, w} R ι).obj V =
      WRepCat.of
        ((WeakRep.natural R (LaurentPoly R ι) (ToralWitt R ι)).shenLarsson
          (toralWittCrossedHom R ι) V) := rfl

/-- Shen–Larsson twisting endofunctor on `WRepCat (ToralWitt R ι)` for a fixed `gl_ι`-module `V`. -/
noncomputable def toralWittTwistingFunctor (V : LieModCat.{w₁} R (Matrix ι ι R)) :
    WRepCat.{max w₁ w₂} R (LaurentPoly R ι) (ToralWitt R ι) ⥤
      WRepCat.{max w₁ w₂} R (LaurentPoly R ι) (ToralWitt R ι) :=
  GeneralizedWitt.shenLarssonTwistingFunctor (toralDeriv_comm R ι) V
end Functors

section PartialComparison
variable (R ι : Type*) [CommRing R] [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Base-preserving Lie–Rinehart equivalence `ToralWitt R ι ≃ₗ⁅AlgEquiv.refl⁆ PartialWitt R ι`
comparing the `{d_i}` and `{∂_i}` realizations of `Der_R(A_ι)`. -/
noncomputable def toralWittEquivPartialWitt :
    ToralWitt R ι ≃ₗ⁅(AlgEquiv.refl : LaurentPoly R ι ≃ₐ[R] LaurentPoly R ι)⁆ PartialWitt R ι :=
  toralWittEquivDer.trans partialWittEquivDer.symm

omit [DecidableEq ι] in
@[simp, grind =] theorem coeff_toralWittEquivPartialWitt (w : ToralWitt R ι) (i : ι) :
    (toralWittEquivPartialWitt R ι w).coeff i = w.coeff i * laurentCoord i := by
  change ((partialWittEquivDer (R := R) (ι := ι)).symm (toralWittEquivDer w)).coeff i = _
  rw [coeff_partialWittEquivDer_symm, toralWittEquivDer_apply, anchor_toralWitt_coord]

/-- Crossed homomorphism `ToralWitt R ι → LaurentPoly R ι ⊗[R] Matrix ι ι R` obtained by
transporting `GeneralizedWitt.crossedHom (laurentPDeriv_comm R ι)` along
`toralWittEquivPartialWitt R ι`. -/
noncomputable def partialTransportedCrossedHom :
    _root_.LieAlgebra.CrossedHom
      (scalarLieAction R (LaurentPoly R ι) (ToralWitt R ι) (Matrix ι ι R)).toLieHom where
  toLinearMap := (GeneralizedWitt.crossedHom (laurentPDeriv_comm R ι)).toLinearMap.comp
    (toralWittEquivPartialWitt R ι).toLieEquiv.toLinearMap
  map_lie_crossed' w z := by
    let e := toralWittEquivPartialWitt R ι
    have hact (u : ToralWitt R ι) (t : LaurentPoly R ι ⊗[R] Matrix ι ι R) :
        (scalarLieAction R (LaurentPoly R ι) (PartialWitt R ι) (Matrix ι ι R)).toLieHom (e u) t =
          (scalarLieAction R (LaurentPoly R ι) (ToralWitt R ι) (Matrix ι ι R)).toLieHom u t :=
      t.inductionOn
        (fun a M ↦ by simp [e.apply_lie_refl])
        (fun _ _ ih₁ ih₂ ↦ by simp only [map_add, ih₁, ih₂])
    change GeneralizedWitt.crossedHom (laurentPDeriv_comm R ι) (e ⁅w, z⁆) = _
    rw [e.map_lie, (GeneralizedWitt.crossedHom (laurentPDeriv_comm R ι)).map_lie_crossed,
      hact w, hact z]
    rfl

@[simp, grind =] theorem partialTransportedCrossedHom_apply (w : ToralWitt R ι) :
    partialTransportedCrossedHom R ι w =
      GeneralizedWitt.crossedHom (laurentPDeriv_comm R ι) (toralWittEquivPartialWitt R ι w) := rfl

/-- Over `[Nontrivial R]` and `[Nonempty ι]`, the `{∂_i}`-model crossed homomorphism transported to
`ToralWitt R ι` differs strictly from `toralWittCrossedHom R ι`. -/
theorem partialTransportedCrossedHom_ne_toralWittCrossedHom [Nontrivial R] [Nonempty ι] :
    partialTransportedCrossedHom R ι ≠ toralWittCrossedHom R ι := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  intro heq
  let w₀ : ToralWitt R ι := GeneralizedWitt.basisVec i₀
  have h1 := congrArg (tensorMatrixEntry i₀ i₀)
    (congrArg (fun H : _root_.LieAlgebra.CrossedHom _ ↦ H w₀) heq)
  rw [partialTransportedCrossedHom_apply, tensorMatrixEntry_crossedHom,
    coeff_toralWittEquivPartialWitt, toralWittCrossedHom_def,
    GeneralizedWitt.crossedHom_basisVec, map_zero] at h1
  simp [w₀] at h1
end PartialComparison
end CrossedHomAndNaturalFunctor

end Papers.arxiv_1908_02549

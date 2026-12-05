module

public import PaperLib.RingTheory.MvPolynomial.GenericDeterminant.Basic
public import PaperLib.RingTheory.MvPolynomial.GenericDeterminant.Primitive
public import Papers.arxiv_1901_11109.Defs

import PaperLib.LinearAlgebra.Matrix.Adjugate

/-!
# Algebraic and Determinantal Preliminaries for the Double Sylvester Determinant

This module formalizes the commutative-algebra and determinantal preliminaries from Section 3 of
Darij Grinberg, *A double Sylvester determinant*, `arXiv:1901.11109v3`
(DOI `10.26493/1855-3974.2248.d3f`, `CC0 1.0`: `https://creativecommons.org/publicdomain/zero/1.0/`,
`bisyl.tex`, lines 409–637):

1. **UFD and quotient-domain preliminaries**: unique factorization for multivariate polynomials over
   `ℤ` (`mvPolynomial_int_uniqueFactorizationMonoid`) and integral-domain quotients modulo an
   irreducible principal ideal in a UFD (`isDomain_span_singleton_of_irreducible`).
2. **Content, Gauss's lemma, coprimality, and generic determinant irreducibility**: specialization
   of multivariate Gauss irreducibility
   (`isPrimitive_irreducible_iff_irreducible_map_fractionRing`), disjoint-variable relative
   primality and common-multiple divisibility
   (`isPrimitive_isRelPrime_and_mul_dvd_of_disjoint_degreeOf`), and irreducibility of the generic
   `n × n` determinant over `ℤ` (`irreducible_det_mvPolynomialX_fin_int`).
3. **Localization and matrix preliminaries**: injectivity, domain preservation, and divisibility
   descent for localizations at regular multiplicative subsets
   (`localization_props_of_le_nonZeroDivisors`), singularity from a nontrivial right kernel vector
   over an integral domain (`det_eq_zero_of_mulVec_eq_zero`), and the Cauchy–Binet minor-expansion
   formula for `submatrixCard` (`det_submatrixCard_mul`, `det_submatrixCard_mul_finset`).

## Main declarations

* `Papers.arxiv_1901_11109.mvPolynomial_int_uniqueFactorizationMonoid`
* `Papers.arxiv_1901_11109.isDomain_span_singleton_of_irreducible`
* `Papers.arxiv_1901_11109.isPrimitive_irreducible_iff_irreducible_map_fractionRing`
* `Papers.arxiv_1901_11109.isPrimitive_isRelPrime_and_mul_dvd_of_disjoint_degreeOf`
* `Papers.arxiv_1901_11109.irreducible_det_mvPolynomialX_fin_int`
* `Papers.arxiv_1901_11109.localization_props_of_le_nonZeroDivisors`
* `Papers.arxiv_1901_11109.det_eq_zero_of_mulVec_eq_zero`
* `Papers.arxiv_1901_11109.det_submatrixCard_mul`
* `Papers.arxiv_1901_11109.det_submatrixCard_mul_finset`

## Source correspondence

All references are to `bisyl.tex` (`arXiv:1901.11109v3`), Section 3 (lines 409–637):

* Proposition 3.1 (lines 428–431): `mvPolynomial_int_uniqueFactorizationMonoid`.
* Proposition 3.2 (lines 441–445): `isDomain_span_singleton_of_irreducible`.
* Proposition 3.3 (lines 460–468): `isPrimitive_irreducible_iff_irreducible_map_fractionRing`.
* Proposition 3.4 (lines 470–477): `isPrimitive_isRelPrime_and_mul_dvd_of_disjoint_degreeOf`.
* Corollary 3.5 (lines 485–491): `irreducible_det_mvPolynomialX_fin_int`.
* Proposition 3.6 (lines 550–568): `localization_props_of_le_nonZeroDivisors` (parts (a), (b),
  and (c); part (c) delegates directly to `IsLocalization.algebraMap_dvd_algebraMap_iff`).
* Proposition 3.7 (lines 574–589): `det_eq_zero_of_mulVec_eq_zero`.
* Lemma 3.8 (lines 614–628): `det_submatrixCard_mul`, `det_submatrixCard_mul_finset`.

Note that `PaperLib.RingTheory.GenericDeterminant` proves the sharper general theorems
`MvPolynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map` (over arbitrary GCD
domains), `MvPolynomial.IsPrimitive.isRelPrime_of_disjoint_degreeOf` and
`MvPolynomial.IsPrimitive.mul_dvd_of_disjoint_degreeOf` (over arbitrary commutative semirings
without zero divisors), and `Matrix.irreducible_det_mvPolynomialX_fin` (over arbitrary integral
domains).
-/

@[expose] public section

open scoped nonZeroDivisors

namespace Papers.arxiv_1901_11109

/-- **Proposition 3.1**: A polynomial ring over `ℤ` in finitely many indeterminates is a unique
factorization domain. -/
theorem mvPolynomial_int_uniqueFactorizationMonoid (σ : Type*) [Finite σ] :
    UniqueFactorizationMonoid (MvPolynomial σ ℤ) := by
  let _ := Fintype.ofFinite σ
  refine (MvPolynomial.renameEquiv ℤ
    (Fintype.equivFin σ)).toMulEquiv.symm.uniqueFactorizationMonoid ?_
  induction Fintype.card σ with
  | zero =>
    exact (MvPolynomial.isEmptyAlgEquiv ℤ (Fin 0)).toMulEquiv.symm.uniqueFactorizationMonoid
      inferInstance
  | succ d _ =>
    exact (MvPolynomial.finSuccEquiv ℤ d).toMulEquiv.symm.uniqueFactorizationMonoid inferInstance

/-- **Proposition 3.3**: If `U` is a UFD with fraction field `F`, then a primitive polynomial
`p : MvPolynomial σ U` is irreducible over `U` if and only if its image over `F` is irreducible. -/
theorem isPrimitive_irreducible_iff_irreducible_map_fractionRing {U : Type*} [CommRing U]
    [IsDomain U] [UniqueFactorizationMonoid U] (F : Type*) [Field F] [Algebra U F]
    [IsFractionRing U F] {σ : Type*} {p : MvPolynomial σ U} (hp : p.IsPrimitive) :
    Irreducible p ↔ Irreducible (p.map (algebraMap U F)) :=
  PaperLib.MvPolynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hp

/-- **Proposition 3.4**: Two primitive polynomials over a UFD `U` that share no indeterminate of
positive partial degree are relatively prime, and their product divides any common multiple. -/
theorem isPrimitive_isRelPrime_and_mul_dvd_of_disjoint_degreeOf {U : Type*} [CommRing U]
    [IsDomain U] [UniqueFactorizationMonoid U] {σ : Type*} {p q : MvPolynomial σ U}
    (hp : p.IsPrimitive) (hq : q.IsPrimitive)
    (hdisj : ∀ i : σ, ¬ (0 < p.degreeOf i ∧ 0 < q.degreeOf i)) :
    IsRelPrime p q ∧ ∀ r : MvPolynomial σ U, p ∣ r → q ∣ r → p * q ∣ r :=
  ⟨PaperLib.MvPolynomial.IsPrimitive.isRelPrime_of_disjoint_degreeOf hp hq hdisj,
   fun _ hpr hqr ↦
     PaperLib.MvPolynomial.IsPrimitive.mul_dvd_of_disjoint_degreeOf hp hq hdisj hpr hqr⟩

/-- **Proposition 3.2**: The quotient of a UFD `R` by the principal ideal generated by an
irreducible element `p` is an integral domain. -/
theorem isDomain_span_singleton_of_irreducible {R : Type*} [CommRing R]
    [UniqueFactorizationMonoid R] {p : R} (hp : Irreducible p) :
    IsDomain (R ⧸ Ideal.span {p}) := by
  rw [Ideal.Quotient.isDomain_iff_prime, Ideal.span_singleton_prime hp.ne_zero]
  exact UniqueFactorizationMonoid.irreducible_iff_prime.mp hp

/-- **Proposition 3.6**: For a localization `L` of a commutative ring `K` at a submonoid `S` of
regular elements (`S ≤ K⁰`): (a) the canonical map `K →+* L` is injective; (b) if `K` is an
integral domain, so is `L`; and (c) `algebraMap K L a ∣ algebraMap K L b` holds in `L` iff
`a ∣ s * b` in `K` for some `s ∈ S`. -/
theorem localization_props_of_le_nonZeroDivisors {K : Type*} [CommRing K] {S : Submonoid K}
    (L : Type*) [CommRing L] [Algebra K L] [IsLocalization S L] (hS : S ≤ K⁰) :
    Function.Injective (algebraMap K L) ∧
      (IsDomain K → IsDomain L) ∧
      ∀ a b : K, algebraMap K L a ∣ algebraMap K L b ↔ ∃ s ∈ S, a ∣ s * b :=
  ⟨IsLocalization.injective L hS,
   fun _ ↦ IsLocalization.isDomain_of_le_nonZeroDivisors L hS,
   fun _ _ ↦ PaperLib.IsLocalization.algebraMap_dvd_algebraMap_iff S L⟩

section MatrixPreliminaries

open Matrix

/-- **Corollary 3.5**: For every positive integer `n`, the determinant of the generic `n × n`
matrix over `ℤ` is irreducible in `MvPolynomial (Fin n × Fin n) ℤ`. -/
theorem irreducible_det_mvPolynomialX_fin_int {n : ℕ} (hn : 0 < n) :
    Irreducible (mvPolynomialX (Fin n) (Fin n) ℤ).det :=
  PaperLib.Matrix.irreducible_det_mvPolynomialX_fin hn

/-- **Proposition 3.7**: If a square matrix `W` over an integral domain `M` annihilates a nonzero
column vector `u`, then `W.det = 0`. -/
theorem det_eq_zero_of_mulVec_eq_zero {P M : Type*} [Fintype P] [DecidableEq P] [CommRing M]
    [IsDomain M] (W : Matrix P P M) {u : P → M} (hu : u ≠ 0) (hWu : W *ᵥ u = 0) :
    W.det = 0 :=
  Matrix.exists_mulVec_eq_zero_iff.mp ⟨u, hu, hWu⟩

/-- **Lemma 3.8** (Cauchy–Binet minor expansion): the `k × k` minor of `A * B` on `P` and `Q`
equals the sum over all `k`-element subsets `R_sub` of `Fin p` of
`det (submatrixCard A P R_sub) * det (submatrixCard B R_sub Q)`. -/
theorem det_submatrixCard_mul {R : Type*} [CommRing R] {n m p k : ℕ}
    (A : Matrix (Fin n) (Fin p) R) (B : Matrix (Fin p) (Fin m) R)
    (P : Set.powersetCard (Fin n) k) (Q : Set.powersetCard (Fin m) k) :
    (submatrixCard (A * B) P Q).det =
      ∑ R_sub : Set.powersetCard (Fin p) k,
        (submatrixCard A P R_sub).det * (submatrixCard B R_sub Q).det := by
  let eP : Fin k ↪o Fin n := P.1.orderEmbOfFin P.2
  let eQ : Fin k ↪o Fin m := Q.1.orderEmbOfFin Q.2
  have hprod : submatrixCard (A * B) P Q = A.submatrix eP id * B.submatrix id eQ := by
    ext i j
    simp [submatrixCard_apply, Matrix.mul_apply, eP, eQ]
  rw [hprod, det_mul_eq_sum_fin_orderEmb, ← Set.powersetCard.ofFinEmbEquiv.symm.sum_comp]
  refine Finset.sum_congr rfl fun R_sub _ ↦ ?_
  have hA : (A.submatrix eP id).submatrix id (Set.powersetCard.ofFinEmbEquiv.symm R_sub) =
      submatrixCard A P R_sub := by
    rw [submatrixCard_def, Set.powersetCard.ofFinEmbEquiv_symm_apply]
    rfl
  have hB : (B.submatrix id eQ).submatrix (Set.powersetCard.ofFinEmbEquiv.symm R_sub) id =
      submatrixCard B R_sub Q := by
    rw [submatrixCard_def, Set.powersetCard.ofFinEmbEquiv_symm_apply]
    rfl
  rw [hA, hB]

/-- **Lemma 3.8** (Finset version of `det_submatrixCard_mul`): sums over
`R_set ∈ (Finset.univ : Finset (Fin p)).powersetCard k`. -/
theorem det_submatrixCard_mul_finset {R : Type*} [CommRing R] {n m p k : ℕ}
    (A : Matrix (Fin n) (Fin p) R) (B : Matrix (Fin p) (Fin m) R)
    (P : Finset (Fin n)) (hP : P.card = k) (Q : Finset (Fin m)) (hQ : Q.card = k) :
    (submatrixCard (A * B) ⟨P, hP⟩ ⟨Q, hQ⟩).det =
      ∑ R_set ∈ (Finset.univ : Finset (Fin p)).powersetCard k,
        if hR : R_set.card = k then
          (submatrixCard A ⟨P, hP⟩ ⟨R_set, hR⟩).det *
            (submatrixCard B ⟨R_set, hR⟩ ⟨Q, hQ⟩).det
        else 0 := by
  rw [det_submatrixCard_mul]
  refine Finset.sum_bij (fun S _ ↦ S.1) ?_ ?_ ?_ ?_
  · intro S _
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩
  · intro S₁ _ S₂ _ h
    exact Subtype.ext h
  · intro R_set hR
    exact ⟨⟨R_set, (Finset.mem_powersetCard.mp hR).2⟩, Finset.mem_univ _, rfl⟩
  · intro S _
    rw [dite_eq_left (Set.powersetCard.mem_iff.mp S.2)]

end MatrixPreliminaries

end Papers.arxiv_1901_11109

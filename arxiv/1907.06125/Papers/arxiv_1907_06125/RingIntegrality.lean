module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, "Integrality over ideal
   semifiltrations", arXiv:1907.06125v1 (2019-07-13), https://arxiv.org/abs/1907.06125v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied.
   See README.md.
-/

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Mathlib.RingTheory.Adjoin.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TFAE

/-!
# Integrality over rings (§0–§1)

This file formalizes Sections 0 and 1 (`integrality-merged.tex`, lines 263–1945) of
Darij Grinberg's paper *"Integrality over ideal semifiltrations"* (`arXiv:1907.06125v1`,
2019-07-13), under standard Lean axioms.

## Main declarations

- `IsNGenerated`: finite generation of a module by `n` elements (Definition 0.4), together
  with `_def`, `_iff`, `isNGenerated_iff_exists_fintype`, and `isNGenerated_submodule_iff`.
- `span_range_le_of_forall_mem`: containment of a generated submodule (Lemma 0.3).
- `IsMonicOfFormalDegree`: monic polynomials of formal degree `n`, allowing degree `n`
  even over the zero ring (`Subsingleton A`), matching Grinberg's usage in Theorem 1.1,
  Theorem 1.6, and Lemma 1.8, and agreeing with `Polynomial.IsMonicOfDegree` over
  nontrivial rings.
- `IsNIntegralCondA`, `IsNIntegralCondB`, `IsNIntegralCondC`, `IsNIntegralCondD`, and
  `theorem1_tfae`: the four-way equivalence of Theorem 1.1 characterizing `n`-integrality.
- `IsNIntegral`: `n`-integrality (Definition 1.2) and its equivalence with `IsIntegral`
  (`isIntegral_iff_exists_isNIntegral`).
- `prop_integr_u_v`: monotonicity in the degree bound `q ≤ p` (Proposition 1.4).
- `theorem4`: transitivity of `n`-integrality (`A → A[v] → B`, Theorem 1.5).
- `theorem5a`, `lem_monic_shift`, `theorem5b`, `theorem5c`,
  `cor_neg_int`, `cor_sub_int`: integrality of base scalars, sums, products, negatives,
  and differences (Theorems 1.6–1.7, Lemma 1.8, Corollaries 1.9–1.10).
- `theorem2`, `corollary3`, `isIntegral_of_mem_adjoin_of_mem_adjoin_inv`, `corollary6`:
  integrality of truncated polynomial shifts and applications (Theorem 1.11,
  Corollaries 1.12–1.13).
- `isNIntegral_inv_of_inv_mem_adjoin`, `not_isIntegral_half_int_rat`: corrected inverse
  integrality result and counterexample to the prose remark after Corollary 1.13.

## Source correspondence

Formalized from `integrality-merged.tex` (`arXiv:1907.06125v1`), lines 263–1945:
- §0 (Definitions 0.1–0.2, Lemma 0.3, Definitions 0.4–0.6): `IsNGenerated`,
  `span_range_le_of_forall_mem`, `superring_algebraMap_apply`, `superring_smul_def`.
- §1.1 (Theorem 1.1, Definition 1.2, Lemma 1.3, Proposition 1.4): `IsMonicOfFormalDegree`,
  `IsNIntegralCondA`–`D`, `lem_adj`, `theorem1_tfae`, `IsNIntegral`,
  `isIntegral_iff_exists_isNIntegral`, `prop_integr_u_v`.
- §1.2 (Theorem 1.5): `theorem4`.
- §1.3 (Theorems 1.6–1.7, Lemma 1.8, Corollaries 1.9–1.10):
  `theorem5a`, `lem_monic_shift`, `theorem5b`, `theorem5c`,
  `cor_neg_int`, `cor_sub_int`.
- §1.4 (Theorem 1.11, Corollaries 1.12–1.13): `theorem2`, `corollary3`,
  `isIntegral_of_mem_adjoin_of_mem_adjoin_inv`, `corollary6`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for details on the prose remark immediately
following Corollary 1.13 (`integrality-merged.tex`, lines 1885–1889 in `arXiv:1907.06125v1`),
which swaps $v$ and $v^{-1}$: setting $u = v^{-1}$ in Corollary 1.13 (since $vu = 1$ is
$1$-integral over $A$) proves that $v^{-1}$ is integral over $A$
(`isNIntegral_inv_of_inv_mem_adjoin`), not $v$ (counterexample at $v = 1/2 \in \mathbb{Q}$
over $\mathbb{Z}$ in `not_isIntegral_half_int_rat` and `erratum_folklore_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_1907_06125

open Polynomial

universe u v w

/-! ## Section 0: Definitions and notations -/

section Section0

/-- An `A`-module `M` is `n`-generated if it is the `A`-linear span of some family of
`n` elements of `M`. -/
def IsNGenerated (A : Type*) [CommSemiring A] (n : ℕ) (M : Type*) [AddCommMonoid M]
    [Module A M] : Prop :=
  ∃ m : Fin n → M, Submodule.span A (Set.range m) = ⊤

/-- Unfolding equivalence for `IsNGenerated`. -/
theorem isNGenerated_def {A : Type*} [CommSemiring A] {n : ℕ} {M : Type*} [AddCommMonoid M]
    [Module A M] :
    IsNGenerated A n M ↔ ∃ m : Fin n → M, Submodule.span A (Set.range m) = ⊤ :=
  Iff.rfl

/-- Characterization of `IsNGenerated` in terms of `Submodule.span`. -/
@[simp, grind =]
theorem isNGenerated_iff {A : Type*} [CommSemiring A] {n : ℕ} {M : Type*} [AddCommMonoid M]
    [Module A M] :
    IsNGenerated A n M ↔ ∃ m : Fin n → M, Submodule.span A (Set.range m) = ⊤ :=
  Iff.rfl

/-- An `A`-module `M` spanned by a family indexed by a finite type `S` of cardinality `n`
is `n`-generated. -/
theorem isNGenerated_of_fintype {A : Type*} [CommSemiring A] {n : ℕ} {M : Type*}
    [AddCommMonoid M] [Module A M] {S : Type*} [Fintype S] (m : S → M)
    (hcard : Fintype.card S = n) (hspan : Submodule.span A (Set.range m) = ⊤) :
    IsNGenerated A n M := by
  let e : S ≃ Fin n := Fintype.equivFinOfCardEq hcard
  refine ⟨fun i => m (e.symm i), ?_⟩
  have hrange : Set.range (fun i => m (e.symm i)) = Set.range m := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨e.symm i, rfl⟩
    · rintro ⟨s, rfl⟩
      exact ⟨e s, by simp⟩
  rw [hrange, hspan]

/-- An `A`-module `M` is `n`-generated if and only if there exist a finite type `S` of
cardinality `n` and a family `m : S → M` spanning `M`. -/
theorem isNGenerated_iff_exists_fintype {A : Type*} [CommSemiring A] {n : ℕ} {M : Type*}
    [AddCommMonoid M] [Module A M] :
    IsNGenerated A n M ↔
      ∃ (S : Type) (_ : Fintype S) (m : S → M),
        Fintype.card S = n ∧ Submodule.span A (Set.range m) = ⊤ := by
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨Fin n, inferInstance, m, Fintype.card_fin n, hm⟩
  · rintro ⟨S, _, m, hcard, hm⟩
    exact isNGenerated_of_fintype m hcard hm

/-- An `A`-submodule `U` of `M` is `n`-generated if and only if it equals the `A`-linear
span of `n` elements of `M`. -/
theorem isNGenerated_submodule_iff {A : Type*} [CommSemiring A] {n : ℕ} {M : Type*}
    [AddCommMonoid M] [Module A M] (U : Submodule A M) :
    IsNGenerated A n U ↔ ∃ m : Fin n → M, Submodule.span A (Set.range m) = U := by
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨fun i => (m i : M), ?_⟩
    have hmap : Submodule.span A (Set.range (fun i => (m i : M))) =
        Submodule.map U.subtype (Submodule.span A (Set.range m)) := by
      rw [Submodule.map_span]
      congr 1
      ext x
      simp
    rw [hmap, hm, Submodule.map_subtype_top]
  · rintro ⟨m, hm⟩
    have hmem : ∀ i : Fin n, m i ∈ U := fun i => hm ▸ Submodule.subset_span ⟨i, rfl⟩
    refine ⟨fun i => ⟨m i, hmem i⟩, ?_⟩
    apply Submodule.map_injective_of_injective U.injective_subtype
    rw [Submodule.map_span, Submodule.map_subtype_top]
    have hrange : U.subtype '' Set.range (fun i => (⟨m i, hmem i⟩ : U)) = Set.range m := by
      ext x
      simp
    rw [hrange, hm]

/-- An `A`-submodule `U` of `M` equal to the `A`-linear span of a family indexed by a
finite type `S` of cardinality `n` is `n`-generated. -/
theorem isNGenerated_submodule_of_fintype {A : Type*} [CommSemiring A] {n : ℕ} {M : Type*}
    [AddCommMonoid M] [Module A M] {U : Submodule A M} {S : Type*} [Fintype S] (m : S → M)
    (hcard : Fintype.card S = n) (hspan : Submodule.span A (Set.range m) = U) :
    IsNGenerated A n U := by
  rw [isNGenerated_submodule_iff]
  let e : S ≃ Fin n := Fintype.equivFinOfCardEq hcard
  refine ⟨fun i => m (e.symm i), ?_⟩
  have hrange : Set.range (fun i => m (e.symm i)) = Set.range m := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨e.symm i, rfl⟩
    · rintro ⟨s, rfl⟩
      exact ⟨e s, by simp⟩
  rw [hrange, hspan]

/-- An `A`-module is `0`-generated if and only if it is a subsingleton. -/
theorem isNGenerated_zero_iff {A : Type*} [CommSemiring A] {M : Type*} [AddCommMonoid M]
    [Module A M] :
    IsNGenerated A 0 M ↔ Subsingleton M := by
  constructor
  · rintro ⟨m, hm⟩
    have hbot : (⊥ : Submodule A M) = ⊤ := by
      simpa [Set.range_eq_empty] using hm
    refine ⟨fun x y => ?_⟩
    have hx : x ∈ (⊥ : Submodule A M) := hbot ▸ Submodule.mem_top
    have hy : y ∈ (⊥ : Submodule A M) := hbot ▸ Submodule.mem_top
    rw [Submodule.mem_bot] at hx hy
    rw [hx, hy]
  · intro _
    refine ⟨Fin.elim0, ?_⟩
    ext x
    simp [Subsingleton.elim x 0]

/-- An `A`-submodule `U` of `M` is `0`-generated if and only if `U = ⊥`. -/
theorem isNGenerated_submodule_zero_iff {A : Type*} [CommSemiring A] {M : Type*}
    [AddCommMonoid M] [Module A M] (U : Submodule A M) :
    IsNGenerated A 0 U ↔ U = ⊥ := by
  rw [isNGenerated_zero_iff]
  constructor
  · intro _
    ext x
    simp only [Submodule.mem_bot]
    refine ⟨fun hx => ?_, fun hx => hx ▸ U.zero_mem⟩
    exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : U) 0)
  · rintro rfl
    infer_instance

/-- If every member of a family `m : S → M` lies in an `A`-submodule `N`, then the
`A`-linear span of `m` is contained in `N`. -/
theorem span_range_le_of_forall_mem {A : Type*} [CommSemiring A] {M : Type*}
    [AddCommMonoid M] [Module A M] {N : Submodule A M} {S : Type*} (m : S → M)
    (hm : ∀ s : S, m s ∈ N) :
    Submodule.span A (Set.range m) ≤ N :=
  Submodule.span_le.mpr (Set.range_subset_iff.mpr hm)

/-- A subring `A` of a commutative ring `B` gives `B` a canonical `A`-algebra structure
whose structure map is subtype inclusion. -/
theorem superring_algebraMap_apply {B : Type*} [CommRing B] (A : Subring B) (a : A) :
    algebraMap A B a = (a : B) :=
  rfl

/-- Scalar multiplication on `B` by a subring `A ≤ B` is multiplication in `B`. -/
theorem superring_smul_def {B : Type*} [CommRing B] (A : Subring B) (a : A) (b : B) :
    a • b = (a : B) * b :=
  rfl

end Section0

/-! ## Section 1: Formal monic degree and the fundamental equivalence -/

section MonicFormalDegree

/-- A polynomial `P : A[X]` is monic of formal degree `n` if `P.natDegree ≤ n` and
`P.coeff n = 1`. Over a nontrivial ring this coincides with `Polynomial.IsMonicOfDegree P n`,
while over the zero ring `P = 0` remains monic of every formal degree `n`. -/
def IsMonicOfFormalDegree {A : Type*} [CommRing A] (P : A[X]) (n : ℕ) : Prop :=
  P.natDegree ≤ n ∧ P.coeff n = 1

/-- Unfolding equivalence for `IsMonicOfFormalDegree`. -/
theorem isMonicOfFormalDegree_def {A : Type*} [CommRing A] {P : A[X]} {n : ℕ} :
    IsMonicOfFormalDegree P n ↔ P.natDegree ≤ n ∧ P.coeff n = 1 :=
  Iff.rfl

/-- Characterization of `IsMonicOfFormalDegree`. -/
@[simp, grind =]
theorem isMonicOfFormalDegree_iff {A : Type*} [CommRing A] {P : A[X]} {n : ℕ} :
    IsMonicOfFormalDegree P n ↔ P.natDegree ≤ n ∧ P.coeff n = 1 :=
  Iff.rfl

/-- A polynomial that is monic of formal degree `n` is monic. -/
theorem isMonicOfFormalDegree_monic {A : Type*} [CommRing A] {P : A[X]} {n : ℕ}
    (hP : IsMonicOfFormalDegree P n) : P.Monic :=
  Polynomial.monic_of_natDegree_le_of_coeff_eq_one n hP.1 hP.2

/-- A polynomial is monic of formal degree `n` if and only if it can be written as
`X ^ n + ∑ k : Fin n, C (a k) * X ^ k.val`. -/
theorem isMonicOfFormalDegree_iff_exists_coeffs {A : Type*} [CommRing A] {P : A[X]}
    {n : ℕ} :
    IsMonicOfFormalDegree P n ↔
      ∃ a : Fin n → A, P = X ^ n + ∑ k : Fin n, C (a k) * X ^ k.val := by
  constructor
  · rintro ⟨hdeg, hcoeff⟩
    refine ⟨fun k => P.coeff k.val, ?_⟩
    have hsum := Polynomial.as_sum_range_C_mul_X_pow' P (Nat.lt_succ_of_le hdeg)
    rw [Finset.sum_range_succ, hcoeff, map_one, one_mul, add_comm] at hsum
    nth_rw 1 [hsum]
    congr 1
    exact (Fin.sum_univ_eq_sum_range (fun i => C (P.coeff i) * X ^ i) n).symm
  · rintro ⟨a, rfl⟩
    refine ⟨?_, ?_⟩
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le (natDegree_X_pow_le n) ?_)
      exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ =>
        (natDegree_C_mul_X_pow_le (a k) k.val).trans k.isLt.le
    · rw [coeff_add, coeff_X_pow_self, finsetSum_coeff]
      have hzero : (∑ k : Fin n, (C (a k) * X ^ k.val).coeff n) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [coeff_C_mul_X_pow, ite_eq_right_iff]
        intro hk
        exact absurd hk.symm k.isLt.ne
      rw [hzero, add_zero]

/-- Over a nontrivial ring, `IsMonicOfFormalDegree P n` coincides with Mathlib's
`Polynomial.IsMonicOfDegree P n`. -/
theorem isMonicOfFormalDegree_iff_isMonicOfDegree {A : Type*} [CommRing A] [Nontrivial A]
    {P : A[X]} {n : ℕ} :
    IsMonicOfFormalDegree P n ↔ P.IsMonicOfDegree n :=
  (Polynomial.isMonicOfDegree_iff P n).symm

/-- Pushing a polynomial forward along a ring homomorphism preserves formal monic degree. -/
theorem isMonicOfFormalDegree_map {A C : Type*} [CommRing A] [CommRing C] (f : A →+* C)
    {P : A[X]} {n : ℕ} (hP : IsMonicOfFormalDegree P n) :
    IsMonicOfFormalDegree (P.map f) n := by
  refine ⟨natDegree_map_le.trans hP.1, ?_⟩
  rw [coeff_map, hP.2, map_one]

/-- A polynomial is monic of formal degree `0` if and only if it equals `1`. -/
theorem isMonicOfFormalDegree_zero_iff {A : Type*} [CommRing A] {P : A[X]} :
    IsMonicOfFormalDegree P 0 ↔ P = 1 := by
  constructor
  · rintro ⟨hdeg, hcoeff⟩
    have h0 : P.natDegree = 0 := Nat.eq_zero_of_le_zero hdeg
    rw [eq_C_of_natDegree_eq_zero h0, hcoeff, map_one]
  · rintro rfl
    simp

end MonicFormalDegree

section Theorem1

/-- Polynomial-root condition for `n`-integrality of `u : B` over `A`. -/
def IsNIntegralCondA (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B]
    (n : ℕ) (u : B) : Prop :=
  ∃ P : A[X], IsMonicOfFormalDegree P n ∧ Polynomial.aeval u P = 0

/-- Faithful-module condition for `n`-integrality of `u : B` over `A`. -/
def IsNIntegralCondB (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B]
    (n : ℕ) (u : B) : Prop :=
  ∃ (C : Type v) (_ : AddCommGroup C) (_ : Module B C) (_ : Module A C)
    (_ : IsScalarTower A B C) (U : Submodule A C),
    IsNGenerated A n U ∧ (∀ x ∈ U, u • x ∈ U) ∧ (∀ w : B, (∀ x ∈ U, w • x = 0) → w = 0)

/-- Submodule-containing-`1` condition for `n`-integrality of `u : B` over `A`. -/
def IsNIntegralCondC (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B]
    (n : ℕ) (u : B) : Prop :=
  ∃ U : Submodule A B, IsNGenerated A n U ∧ (1 : B) ∈ U ∧ ∀ x ∈ U, u * x ∈ U

/-- Explicit power-span condition for `n`-integrality of `u : B` over `A`. -/
def IsNIntegralCondD (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B]
    (n : ℕ) (u : B) : Prop :=
  (Algebra.adjoin A {u}).toSubmodule = Submodule.span A ((u ^ ·) '' (Finset.range n : Set ℕ))

/-- Unfolding equivalence for `IsNIntegralCondA`. -/
theorem isNIntegralCondA_def {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    {n : ℕ} {u : B} :
    IsNIntegralCondA A B n u ↔ ∃ P : A[X], IsMonicOfFormalDegree P n ∧ aeval u P = 0 :=
  Iff.rfl

/-- Unfolding equivalence for `IsNIntegralCondB`. -/
theorem isNIntegralCondB_def {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    {n : ℕ} {u : B} :
    IsNIntegralCondB A B n u ↔
      ∃ (C : Type v) (_ : AddCommGroup C) (_ : Module B C) (_ : Module A C)
        (_ : IsScalarTower A B C) (U : Submodule A C),
        IsNGenerated A n U ∧ (∀ x ∈ U, u • x ∈ U) ∧ (∀ w : B, (∀ x ∈ U, w • x = 0) → w = 0) :=
  Iff.rfl

/-- Unfolding equivalence for `IsNIntegralCondC`. -/
theorem isNIntegralCondC_def {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    {n : ℕ} {u : B} :
    IsNIntegralCondC A B n u ↔
      ∃ U : Submodule A B, IsNGenerated A n U ∧ (1 : B) ∈ U ∧ ∀ x ∈ U, u * x ∈ U :=
  Iff.rfl

/-- Unfolding equivalence for `IsNIntegralCondD`. -/
theorem isNIntegralCondD_def {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    {n : ℕ} {u : B} :
    IsNIntegralCondD A B n u ↔
      (Algebra.adjoin A {u}).toSubmodule =
        Submodule.span A ((u ^ ·) '' (Finset.range n : Set ℕ)) :=
  Iff.rfl

/-- Reformulation of the explicit power-span condition using `Finset.image` when `B` has
decidable equality. -/
theorem isNIntegralCondD_iff_finset_image {A : Type u} {B : Type v} [CommRing A] [CommRing B]
    [Algebra A B] [DecidableEq B] {n : ℕ} {u : B} :
    IsNIntegralCondD A B n u ↔
      (Algebra.adjoin A {u}).toSubmodule =
        Submodule.span A ((Finset.range n).image (u ^ ·)) := by
  simp [IsNIntegralCondD]

/-- Fundamental adjugate identity for square matrices over a commutative ring. -/
theorem lem_adj {B : Type*} [CommRing B] {n : ℕ} (M : Matrix (Fin n) (Fin n) B) :
    Matrix.det M • (1 : Matrix (Fin n) (Fin n) B) = Matrix.adjugate M * M :=
  (Matrix.adjugate_mul M).symm

/-- Any `B`-module `C` (in an arbitrary universe `w`) containing a faithful `n`-generated
`u`-stable `A`-submodule yields a monic polynomial of formal degree `n` annihilating `u`. -/
theorem isNIntegralCondB_to_condA {A : Type u} {B : Type v} {C : Type w} [CommRing A]
    [CommRing B] [Algebra A B] [AddCommGroup C] [Module B C] [Module A C]
    [IsScalarTower A B C] {n : ℕ} {u : B} (U : Submodule A C) (hgen : IsNGenerated A n U)
    (hstab : ∀ x ∈ U, u • x ∈ U) (hfaith : ∀ w : B, (∀ x ∈ U, w • x = 0) → w = 0) :
    IsNIntegralCondA A B n u := by
  rw [isNGenerated_submodule_iff] at hgen
  obtain ⟨m, hm⟩ := hgen
  have hmem : ∀ i : Fin n, m i ∈ U := fun i => hm ▸ Submodule.subset_span ⟨i, rfl⟩
  have hcoeff : ∀ k : Fin n, ∃ a : Fin n → A, ∑ i : Fin n, a i • m i = u • m k := by
    intro k
    have huk : u • m k ∈ Submodule.span A (Set.range m) := hm.symm ▸ hstab _ (hmem k)
    exact (Submodule.mem_span_range_iff_exists_fun A).mp huk
  choose a ha using hcoeff
  let S : Matrix (Fin n) (Fin n) A := Matrix.of a
  let P : A[X] := S.charpoly
  refine ⟨P, ?_, ?_⟩
  · rcases subsingleton_or_nontrivial A with hA | hA
    · rw [Subsingleton.elim P 0]
      exact ⟨by simp, Subsingleton.elim _ _⟩
    · refine ⟨(Matrix.charpoly_natDegree_eq_dim S).trans_le (Fintype.card_fin n).le, ?_⟩
      have hdeg : P.natDegree = n :=
        (Matrix.charpoly_natDegree_eq_dim S).trans (Fintype.card_fin n)
      rw [← hdeg]
      exact (Matrix.charpoly_monic S).leadingCoeff
  · apply hfaith
    let M : Matrix (Fin n) (Fin n) B :=
      Matrix.scalar (Fin n) u - S.map (algebraMap A B)
    have hdet : aeval u P = M.det := by
      rw [aeval_def, eval₂_eq_eval_map, ← Matrix.charpoly_map, Matrix.eval_charpoly]
    have hrow : ∀ k : Fin n, ∑ i : Fin n, M k i • m i = 0 := by
      intro k
      calc
        ∑ i : Fin n, M k i • m i
            = ∑ i : Fin n,
                ((Matrix.diagonal (fun _ => u) k i • m i) -
                  ((algebraMap A B (a k i)) • m i)) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              simp [M, S, sub_smul]
        _ = (∑ i : Fin n, Matrix.diagonal (fun _ => u) k i • m i) -
              (∑ i : Fin n, (algebraMap A B (a k i)) • m i) := by
              rw [Finset.sum_sub_distrib]
        _ = u • m k - ∑ i : Fin n, a k i • m i := by
              congr 1
              · rw [Finset.sum_eq_single k]
                · simp
                · intro i _ hik
                  simp [Matrix.diagonal_apply_ne _ hik.symm]
                · intro hk
                  exact absurd (Finset.mem_univ k) hk
              · refine Finset.sum_congr rfl fun i _ => ?_
                exact algebraMap_smul B (a k i) (m i)
        _ = 0 := sub_eq_zero.mpr (ha k).symm
    have hgen_zero : ∀ j : Fin n, aeval u P • m j = 0 := by
      intro j
      rw [hdet]
      have hadj : M.det • (1 : Matrix (Fin n) (Fin n) B) = M.adjugate * M := lem_adj M
      calc
        M.det • m j = ∑ k : Fin n, (M.det • (1 : Matrix (Fin n) (Fin n) B)) j k • m k := by
              rw [Finset.sum_eq_single j]
              · simp
              · intro k _ hkj
                simp [Matrix.one_apply_ne hkj.symm]
              · intro hj
                exact absurd (Finset.mem_univ j) hj
        _ = ∑ k : Fin n, (M.adjugate * M) j k • m k := by rw [hadj]
        _ = ∑ k : Fin n, (∑ i : Fin n, M.adjugate j i * M i k) • m k := by
              simp [Matrix.mul_apply]
        _ = ∑ k : Fin n, ∑ i : Fin n, M.adjugate j i • (M i k • m k) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_smul]
              refine Finset.sum_congr rfl fun i _ => mul_smul _ _ _
        _ = ∑ i : Fin n, M.adjugate j i • (∑ k : Fin n, M i k • m k) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.smul_sum]
        _ = 0 := by simp [hrow]
    intro x hx
    rw [← hm] at hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨j, rfl⟩
      exact hgen_zero j
    · exact smul_zero _
    · intro x y _ _ hx0 hy0
      rw [smul_add, hx0, hy0, add_zero]
    · intro r x _ hx0
      calc
        aeval u P • (r • x)
            = aeval u P • ((algebraMap A B r) • x) := by rw [algebraMap_smul]
        _ = (aeval u P * algebraMap A B r) • x := (mul_smul _ _ _).symm
        _ = (algebraMap A B r * aeval u P) • x := by rw [mul_comm]
        _ = (algebraMap A B r) • (aeval u P • x) := mul_smul _ _ _
        _ = 0 := by rw [hx0, smul_zero]

private lemma range_fin_pow_eq {B : Type v} [Monoid B] (u : B) (n : ℕ) :
    Set.range (fun k : Fin n => u ^ k.val) = (u ^ ·) '' (Finset.range n : Set ℕ) := by
  ext x
  simp only [Set.mem_range, Set.mem_image, Finset.mem_coe, Finset.mem_range]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k.val, k.isLt, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨⟨k, hk⟩, rfl⟩

private lemma condA_to_condC {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    {n : ℕ} {u : B} (hA : IsNIntegralCondA A B n u) :
    IsNIntegralCondC A B n u := by
  obtain ⟨P, hP, hPu⟩ := hA
  obtain ⟨a, rfl⟩ := isMonicOfFormalDegree_iff_exists_coeffs.mp hP
  have hrel : u ^ n + ∑ k : Fin n, algebraMap A B (a k) * u ^ k.val = 0 := by
    simpa [aeval_def, eval₂_add, eval₂_finsetSum, eval₂_pow, eval₂_X, eval₂_mul, eval₂_C] using hPu
  have hun : u ^ n = -∑ k : Fin n, algebraMap A B (a k) * u ^ k.val :=
    eq_neg_of_add_eq_zero_left hrel
  let U : Submodule A B := Submodule.span A (Set.range (fun k : Fin n => u ^ k.val))
  refine ⟨U, (isNGenerated_submodule_iff U).mpr ⟨_, rfl⟩, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hu0 : (1 : B) = 0 := by
        simpa using hun
      rw [hu0]
      exact U.zero_mem
    · exact Submodule.subset_span ⟨⟨0, hn⟩, by simp⟩
  · intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨k, rfl⟩
      have huk : u * u ^ k.val = u ^ (k.val + 1) := (pow_succ' u k.val).symm
      rw [huk]
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt k.isLt) with hk | hk
      · exact Submodule.subset_span ⟨⟨k.val + 1, hk⟩, rfl⟩
      · change k.val + 1 = n at hk
        rw [hk, hun]
        refine Submodule.neg_mem _ (Submodule.sum_mem _ fun j _ => ?_)
        rw [← Algebra.smul_def]
        exact U.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩)
    · rw [mul_zero]
      exact U.zero_mem
    · intro x y _ _ hxU hyU
      rw [mul_add]
      exact U.add_mem hxU hyU
    · intro r x _ hxU
      rw [Algebra.smul_def, mul_left_comm, ← Algebra.smul_def]
      exact U.smul_mem r hxU

private lemma condA_to_condD {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    {n : ℕ} {u : B} (hA : IsNIntegralCondA A B n u) :
    IsNIntegralCondD A B n u := by
  obtain ⟨P, hP, hPu⟩ := hA
  obtain ⟨a, rfl⟩ := isMonicOfFormalDegree_iff_exists_coeffs.mp hP
  have hrel : u ^ n + ∑ k : Fin n, algebraMap A B (a k) * u ^ k.val = 0 := by
    simpa [aeval_def, eval₂_add, eval₂_finsetSum, eval₂_pow, eval₂_X, eval₂_mul, eval₂_C] using hPu
  have hun : u ^ n = -∑ k : Fin n, algebraMap A B (a k) * u ^ k.val :=
    eq_neg_of_add_eq_zero_left hrel
  let U : Submodule A B := Submodule.span A ((u ^ ·) '' (Finset.range n : Set ℕ))
  have hU_eq : U = Submodule.span A (Set.range (fun k : Fin n => u ^ k.val)) := by
    rw [range_fin_pow_eq]
  have h1 : (1 : B) ∈ U := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hu0 : (1 : B) = 0 := by simpa using hun
      rw [hu0]
      exact U.zero_mem
    · rw [hU_eq]
      exact Submodule.subset_span ⟨⟨0, hn⟩, by simp⟩
  have hmul : ∀ x ∈ U, u * x ∈ U := by
    intro x hx
    rw [hU_eq] at hx ⊢
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨k, rfl⟩
      rw [← pow_succ']
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt k.isLt) with hk | hk
      · exact Submodule.subset_span ⟨⟨k.val + 1, hk⟩, rfl⟩
      · change k.val + 1 = n at hk
        rw [hk, hun]
        refine Submodule.neg_mem _ (Submodule.sum_mem _ fun j _ => ?_)
        rw [← Algebra.smul_def]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rw [mul_zero]
      exact Submodule.zero_mem _
    · intro x y _ _ hxU hyU
      rw [mul_add]
      exact Submodule.add_mem _ hxU hyU
    · intro r x _ hxU
      rw [Algebra.smul_def, mul_left_comm, ← Algebra.smul_def]
      exact Submodule.smul_mem _ r hxU
  have hpow : ∀ i : ℕ, u ^ i ∈ U := by
    intro i
    induction i with
    | zero => simpa using h1
    | succ i ih =>
      rw [pow_succ']
      exact hmul _ ih
  apply le_antisymm
  · intro x hx
    rw [Subalgebra.mem_toSubmodule, Algebra.adjoin_singleton_eq_range_aeval] at hx
    obtain ⟨Q, rfl⟩ := hx
    change aeval u Q ∈ U
    rw [aeval_def, Polynomial.as_sum_support_C_mul_X_pow Q, eval₂_finsetSum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, ← Algebra.smul_def]
    exact U.smul_mem _ (hpow i)
  · refine Submodule.span_le.mpr ?_
    rintro x ⟨k, _, rfl⟩
    exact (Algebra.adjoin A {u}).pow_mem (Algebra.subset_adjoin rfl) k

/-- The four fundamental characterizations of `n`-integrality are equivalent. -/
theorem theorem1_tfae {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    (n : ℕ) (u : B) :
    [IsNIntegralCondA A B n u,
     IsNIntegralCondB A B n u,
     IsNIntegralCondC A B n u,
     IsNIntegralCondD A B n u].TFAE := by
  tfae_have 1 → 3 := condA_to_condC
  tfae_have 3 → 2 := by
    rintro ⟨U, hgen, h1, hmul⟩
    refine ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, U, hgen, ?_, ?_⟩
    · intro x hx
      exact hmul x hx
    · intro w hw
      simpa using hw 1 h1
  tfae_have 2 → 1 := by
    rintro ⟨C, _, _, _, _, U, hgen, hstab, hfaith⟩
    exact isNIntegralCondB_to_condA U hgen hstab hfaith
  tfae_have 1 → 4 := condA_to_condD
  tfae_have 4 → 3 := by
    intro hD
    refine ⟨(Algebra.adjoin A {u}).toSubmodule, ?_, (Algebra.adjoin A {u}).one_mem, ?_⟩
    · rw [isNIntegralCondD_def] at hD
      rw [hD, ← range_fin_pow_eq]
      exact (isNGenerated_submodule_iff _).mpr ⟨_, rfl⟩
    · intro x hx
      exact (Algebra.adjoin A {u}).mul_mem (Algebra.subset_adjoin rfl) hx
  tfae_finish

/-- An element `u : B` of an `A`-algebra `B` is `n`-integral over `A` if there exists a monic
polynomial of formal degree `n` over `A` annihilating `u`. -/
def IsNIntegral (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B]
    (n : ℕ) (u : B) : Prop :=
  IsNIntegralCondA A B n u

/-- Unfolding equivalence for `IsNIntegral`. -/
theorem isNIntegral_def {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    {n : ℕ} {u : B} :
    IsNIntegral A B n u ↔ IsNIntegralCondA A B n u :=
  Iff.rfl

/-- Characterization of `IsNIntegral` in terms of polynomial coefficients and evaluation. -/
@[simp, grind =]
theorem isNIntegral_iff {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    {n : ℕ} {u : B} :
    IsNIntegral A B n u ↔ ∃ P : A[X], P.natDegree ≤ n ∧ P.coeff n = 1 ∧ aeval u P = 0 := by
  simp [IsNIntegral, IsNIntegralCondA, and_assoc]

/-- Equivalence between `IsNIntegral` and the polynomial-root condition. -/
theorem isNIntegral_iff_condA {A : Type u} {B : Type v} [CommRing A] [CommRing B]
    [Algebra A B] {n : ℕ} {u : B} :
    IsNIntegral A B n u ↔ IsNIntegralCondA A B n u :=
  Iff.rfl

/-- Equivalence between `IsNIntegral` and the faithful-module condition. -/
theorem isNIntegral_iff_condB {A : Type u} {B : Type v} [CommRing A] [CommRing B]
    [Algebra A B] {n : ℕ} {u : B} :
    IsNIntegral A B n u ↔ IsNIntegralCondB A B n u :=
  (theorem1_tfae n u).out 1 2

/-- Equivalence between `IsNIntegral` and the `1`-containing `u`-stable submodule condition. -/
theorem isNIntegral_iff_condC {A : Type u} {B : Type v} [CommRing A] [CommRing B]
    [Algebra A B] {n : ℕ} {u : B} :
    IsNIntegral A B n u ↔ IsNIntegralCondC A B n u :=
  (theorem1_tfae n u).out 1 3

/-- Equivalence between `IsNIntegral` and the power-span description of `A[u]`. -/
theorem isNIntegral_iff_condD {A : Type u} {B : Type v} [CommRing A] [CommRing B]
    [Algebra A B] {n : ℕ} {u : B} :
    IsNIntegral A B n u ↔ IsNIntegralCondD A B n u :=
  (theorem1_tfae n u).out 1 4

/-- A faithful `n`-generated `u`-stable `A`-submodule of an arbitrary `B`-module `C`
witnesses `n`-integrality of `u` over `A`. -/
theorem isNIntegral_of_condB {A : Type u} {B : Type v} {C : Type w} [CommRing A]
    [CommRing B] [Algebra A B] [AddCommGroup C] [Module B C] [Module A C]
    [IsScalarTower A B C] {n : ℕ} {u : B} (U : Submodule A C) (hgen : IsNGenerated A n U)
    (hstab : ∀ x ∈ U, u • x ∈ U) (hfaith : ∀ w : B, (∀ x ∈ U, w • x = 0) → w = 0) :
    IsNIntegral A B n u :=
  isNIntegralCondB_to_condA U hgen hstab hfaith

/-- Classical integrality is equivalent to `n`-integrality for some `n : ℕ`. -/
theorem isIntegral_iff_exists_isNIntegral {A : Type u} {B : Type v} [CommRing A] [CommRing B]
    [Algebra A B] {u : B} :
    IsIntegral A u ↔ ∃ n : ℕ, IsNIntegral A B n u := by
  constructor
  · rintro ⟨P, hmonic, hPu⟩
    refine ⟨P.natDegree, P, ⟨le_rfl, hmonic.leadingCoeff⟩, ?_⟩
    rwa [aeval_def]
  · rintro ⟨n, P, hP, hPu⟩
    refine ⟨P, isMonicOfFormalDegree_monic hP, ?_⟩
    rwa [← aeval_def]

/-- Over a nontrivial ring `A`, `n`-integrality means annihilation by a polynomial satisfying
`Polynomial.IsMonicOfDegree P n`. -/
theorem isNIntegral_iff_exists_isMonicOfDegree {A : Type u} {B : Type v} [CommRing A]
    [Nontrivial A] [CommRing B] [Algebra A B] {n : ℕ} {u : B} :
    IsNIntegral A B n u ↔ ∃ P : A[X], P.IsMonicOfDegree n ∧ aeval u P = 0 := by
  simp only [isNIntegral_iff_condA, isNIntegralCondA_def,
    isMonicOfFormalDegree_iff_isMonicOfDegree]

/-- Transfer of `n`-integrality along a ring homomorphism `g : A →+* C` commuting with the
algebra maps into `B`. -/
theorem isNIntegral_of_ringHom_comp {A : Type u} {C : Type w} {B : Type v}
    [CommRing A] [CommRing C] [CommRing B] [Algebra A B] [Algebra C B] (g : A →+* C)
    (hcomp : (algebraMap C B).comp g = algebraMap A B) {n : ℕ} {u : B}
    (hu : IsNIntegral A B n u) :
    IsNIntegral C B n u := by
  obtain ⟨P, hP, hPu⟩ := hu
  refine ⟨P.map g, isMonicOfFormalDegree_map g hP, ?_⟩
  rw [aeval_def, eval₂_map, hcomp]
  exact hPu

/-- Transfer of `n`-integrality along a ring isomorphism `e : A ≃+* C` commuting with the
algebra maps into `B`. -/
theorem isNIntegral_iff_of_ringEquiv_comp {A : Type u} {C : Type w} {B : Type v}
    [CommRing A] [CommRing C] [CommRing B] [Algebra A B] [Algebra C B] (e : A ≃+* C)
    (hcomp : (algebraMap C B).comp e.toRingHom = algebraMap A B) {n : ℕ} {u : B} :
    IsNIntegral A B n u ↔ IsNIntegral C B n u := by
  refine ⟨isNIntegral_of_ringHom_comp e.toRingHom hcomp,
    isNIntegral_of_ringHom_comp e.symm.toRingHom ?_⟩
  ext c
  have h := RingHom.congr_fun hcomp (e.symm c)
  simpa using h.symm

/-- If `u` is `q`-integral over `A` and `q ≤ p`, then `u` is `p`-integral over `A`. -/
theorem prop_integr_u_v {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    {u : B} {q p : ℕ} (hqp : q ≤ p) (hu : IsNIntegral A B q u) :
    IsNIntegral A B p u := by
  rw [isNIntegral_iff_condD, isNIntegralCondD_def] at hu ⊢
  apply le_antisymm
  · rw [hu]
    refine Submodule.span_mono ?_
    rintro x ⟨i, hi, rfl⟩
    exact ⟨i, Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le hqp), rfl⟩
  · refine Submodule.span_le.mpr ?_
    rintro x ⟨k, _, rfl⟩
    exact (Algebra.adjoin A {u}).pow_mem (Algebra.subset_adjoin rfl) k

end Theorem1

/-! ## Section 1.2–1.3: Transitivity, sums, products, negatives, differences -/

section TransitivityAndArithmetic

/-- Transitivity of `n`-integrality: if `v` is `m`-integral over `A` and `u` is `n`-integral
over `A[v]`, then `u` is `(n * m)`-integral over `A`. -/
theorem theorem4 {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    {m n : ℕ} {v u : B} (hv : IsNIntegral A B m v)
    (hu : IsNIntegral (Algebra.adjoin A {v}) B n u) :
    IsNIntegral A B (n * m) u := by
  rw [isNIntegral_iff_condD, isNIntegralCondD_def] at hv hu
  rw [isNIntegral_iff_condC]
  let U : Submodule A B := (Algebra.adjoin (Algebra.adjoin A {v}) {u}).toSubmodule.restrictScalars A
  let gen : Fin n × Fin m → B := fun ij => v ^ ij.2.val * u ^ ij.1.val
  have hU_span : Submodule.span A (Set.range gen) = U := by
    apply le_antisymm
    · refine span_range_le_of_forall_mem gen ?_
      rintro ⟨i, j⟩
      change v ^ j.val * u ^ i.val ∈ Algebra.adjoin (Algebra.adjoin A {v}) {u}
      have hvj : v ^ j.val ∈ Algebra.adjoin A {v} :=
        (Algebra.adjoin A {v}).pow_mem (Algebra.subset_adjoin rfl) j.val
      have hui : u ^ i.val ∈ Algebra.adjoin (Algebra.adjoin A {v}) {u} :=
        (Algebra.adjoin (Algebra.adjoin A {v}) {u}).pow_mem (Algebra.subset_adjoin rfl) i.val
      have hsmul : (⟨v ^ j.val, hvj⟩ : Algebra.adjoin A {v}) • u ^ i.val =
          v ^ j.val * u ^ i.val := rfl
      rw [← hsmul]
      exact (Algebra.adjoin (Algebra.adjoin A {v}) {u}).smul_mem hui ⟨v ^ j.val, hvj⟩
    · intro x hx
      have hx' : x ∈ (Algebra.adjoin (Algebra.adjoin A {v}) {u}).toSubmodule := hx
      rw [hu, ← range_fin_pow_eq] at hx'
      obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hx'
      have hb_span : ∀ i : Fin n,
          (b i : B) ∈ Submodule.span A (Set.range (fun j : Fin m => v ^ j.val)) := by
        intro i
        rw [range_fin_pow_eq, ← hv]
        exact (b i).2
      choose a ha using fun i => (Submodule.mem_span_range_iff_exists_fun A).mp (hb_span i)
      have hx_eq : x = ∑ ij : Fin n × Fin m, a ij.1 ij.2 • gen ij := by
        calc
          x = ∑ i : Fin n, b i • u ^ i.val := hb.symm
          _ = ∑ i : Fin n, (b i : B) * u ^ i.val := rfl
          _ = ∑ i : Fin n, (∑ j : Fin m, a i j • v ^ j.val) * u ^ i.val := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [ha i]
          _ = ∑ i : Fin n, ∑ j : Fin m, a i j • (v ^ j.val * u ^ i.val) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [smul_mul_assoc]
          _ = ∑ ij : Fin n × Fin m, a ij.1 ij.2 • gen ij :=
                (Fintype.sum_prod_type (fun ij : Fin n × Fin m => a ij.1 ij.2 • gen ij)).symm
      rw [hx_eq]
      exact Submodule.sum_mem _ fun ij _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨ij, rfl⟩)
  refine ⟨U, isNGenerated_submodule_of_fintype gen (by simp) hU_span, ?_, ?_⟩
  · exact (Algebra.adjoin (Algebra.adjoin A {v}) {u}).one_mem
  · intro x hx
    exact (Algebra.adjoin (Algebra.adjoin A {v}) {u}).mul_mem (Algebra.subset_adjoin rfl) hx

/-- Every image of an element of `A` in `B` is `1`-integral over `A`. -/
theorem theorem5a {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B] (a : A) :
    IsNIntegral A B 1 (algebraMap A B a) := by
  refine ⟨X - C a, ⟨?_, ?_⟩, ?_⟩
  · exact (natDegree_sub_le _ _).trans (max_le natDegree_X_le (by simp))
  · simp
  · simp

/-- Translating the indeterminate by a scalar `x` in an `A`-algebra `S` preserves formal
monic degree. -/
theorem lem_monic_shift {A : Type u} {S : Type v} [CommRing A] [CommRing S] [Algebra A S]
    {P : A[X]} {n : ℕ} (x : S) (hP : IsMonicOfFormalDegree P n) :
    IsMonicOfFormalDegree ((P.map (algebraMap A S)).comp (X - Polynomial.C x)) n := by
  rcases subsingleton_or_nontrivial S with hS | hS
  · refine ⟨?_, Subsingleton.elim _ _⟩
    rw [Subsingleton.elim ((P.map (algebraMap A S)).comp (X - Polynomial.C x)) 0]
    simp
  · have := (algebraMap A S).domain_nontrivial
    have hmap : (P.map (algebraMap A S)).IsMonicOfDegree n :=
      isMonicOfFormalDegree_iff_isMonicOfDegree.mp (isMonicOfFormalDegree_map (algebraMap A S) hP)
    have hshift : (X - Polynomial.C x : S[X]).IsMonicOfDegree 1 :=
      Polynomial.isMonicOfDegree_X_sub_one x
    have hcomp := hmap.comp one_ne_zero hshift
    rw [mul_one] at hcomp
    exact isMonicOfFormalDegree_iff_isMonicOfDegree.mpr hcomp

/-- Over a nontrivial `A`-algebra `S`, translating the indeterminate by `x : S` preserves
`Polynomial.IsMonicOfDegree`. -/
theorem lem_monic_shift_nontrivial {A : Type u} {S : Type v} [CommRing A] [CommRing S]
    [Nontrivial S] [Algebra A S] {P : A[X]} {n : ℕ} (x : S) (hP : P.IsMonicOfDegree n) :
    ((P.map (algebraMap A S)).comp (X - Polynomial.C x)).IsMonicOfDegree n := by
  have := (algebraMap A S).domain_nontrivial
  rw [← isMonicOfFormalDegree_iff_isMonicOfDegree] at hP ⊢
  exact lem_monic_shift x hP

/-- If `x` is `m`-integral over `A` and `y` is `n`-integral over `A`, then `x + y` is
`(n * m)`-integral over `A`. -/
theorem theorem5b {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    {m n : ℕ} {x y : B} (hx : IsNIntegral A B m x) (hy : IsNIntegral A B n y) :
    IsNIntegral A B (n * m) (x + y) := by
  obtain ⟨P, hP, hPy⟩ := hy
  let S := Algebra.adjoin A {x}
  let xS : S := ⟨x, Algebra.subset_adjoin rfl⟩
  let Q : S[X] := (P.map (algebraMap A S)).comp (X - Polynomial.C xS)
  have hQ : IsNIntegral S B n (x + y) := by
    refine ⟨Q, lem_monic_shift xS hP, ?_⟩
    rw [aeval_def, eval₂_comp]
    have hsub : eval₂ (algebraMap S B) (x + y) (X - Polynomial.C xS) = y := by
      rw [eval₂_sub, eval₂_X, eval₂_C]
      change (x + y) - x = y
      ring
    rw [hsub, eval₂_map]
    have hcomp : (algebraMap S B).comp (algebraMap A S) = algebraMap A B := rfl
    rw [hcomp, ← aeval_def, hPy]
  exact theorem4 hx hQ

/-- If `x` is `m`-integral over `A` and `y` is `n`-integral over `A`, then `x * y` is
`(n * m)`-integral over `A`. -/
theorem theorem5c {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    {m n : ℕ} {x y : B} (hx : IsNIntegral A B m x) (hy : IsNIntegral A B n y) :
    IsNIntegral A B (n * m) (x * y) := by
  obtain ⟨P, hP, hPy⟩ := hy
  obtain ⟨a, rfl⟩ := isMonicOfFormalDegree_iff_exists_coeffs.mp hP
  have hrel : y ^ n + ∑ k : Fin n, algebraMap A B (a k) * y ^ k.val = 0 := by
    simpa [aeval_def, eval₂_add, eval₂_finsetSum, eval₂_pow, eval₂_X, eval₂_mul, eval₂_C] using hPy
  let S := Algebra.adjoin A {x}
  let xS : S := ⟨x, Algebra.subset_adjoin rfl⟩
  let Q : S[X] := X ^ n + ∑ k : Fin n, Polynomial.C (xS ^ (n - k.val) * algebraMap A S (a k)) *
    X ^ k.val
  have hQ : IsNIntegral S B n (x * y) := by
    refine ⟨Q, isMonicOfFormalDegree_iff_exists_coeffs.mpr ⟨_, rfl⟩, ?_⟩
    have hpow : ∀ k : Fin n, x ^ (n - k.val) * x ^ k.val = x ^ n := fun k => by
      rw [← pow_add, Nat.sub_add_cancel k.isLt.le]
    calc
      aeval (x * y) Q
          = (x * y) ^ n +
              ∑ k : Fin n,
                (x ^ (n - k.val) * algebraMap A B (a k)) * (x * y) ^ k.val := by
            simp only [Q, aeval_def, eval₂_add, eval₂_pow, eval₂_X, eval₂_finsetSum,
              eval₂_mul, eval₂_C]
            simp [xS]
      _ = x ^ n * y ^ n +
              ∑ k : Fin n, x ^ n * (algebraMap A B (a k) * y ^ k.val) := by
            rw [mul_pow]
            congr 1
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [mul_pow]
            calc
              (x ^ (n - k.val) * algebraMap A B (a k)) * (x ^ k.val * y ^ k.val)
                  = (x ^ (n - k.val) * x ^ k.val) * (algebraMap A B (a k) * y ^ k.val) := by ring
              _ = x ^ n * (algebraMap A B (a k) * y ^ k.val) := by rw [hpow k]
      _ = x ^ n * (y ^ n + ∑ k : Fin n, algebraMap A B (a k) * y ^ k.val) := by
            rw [mul_add, Finset.mul_sum]
      _ = 0 := by rw [hrel, mul_zero]
  exact theorem4 hx hQ

/-- If `x` is `m`-integral over `A`, then `-x` is `m`-integral over `A`. -/
theorem cor_neg_int {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    {m : ℕ} {x : B} (hx : IsNIntegral A B m x) :
    IsNIntegral A B m (-x) := by
  have hneg : IsNIntegral A B 1 (algebraMap A B (-1)) := theorem5a (-1)
  have hprod : IsNIntegral A B (1 * m) (x * algebraMap A B (-1)) := theorem5c hx hneg
  simpa using hprod

/-- If `x` is `m`-integral over `A` and `y` is `n`-integral over `A`, then `x - y` is
`(n * m)`-integral over `A`. -/
theorem cor_sub_int {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    {m n : ℕ} {x y : B} (hx : IsNIntegral A B m x) (hy : IsNIntegral A B n y) :
    IsNIntegral A B (n * m) (x - y) := by
  rw [sub_eq_add_neg]
  exact theorem5b hx (cor_neg_int hy)

end TransitivityAndArithmetic

/-! ## Section 1.4: Truncated polynomial shifts and applications -/

section FurtherConsequences

/-- Given a degree-`n` polynomial relation `∑ i ≤ n, a i * v ^ i = 0` with `0 < n` and
`k ≤ n`, the truncated shifted expression `∑ i ≤ n - k, a (i + k) * v ^ i` is `n`-integral
over `A`. -/
theorem theorem2 {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    {n k : ℕ} (hn : 0 < n) {v : B} {a : ℕ → A}
    (hsum : ∑ i ∈ Finset.range (n + 1), algebraMap A B (a i) * v ^ i = 0)
    (hk : k ≤ n) :
    IsNIntegral A B n (∑ i ∈ Finset.range (n - k + 1), algebraMap A B (a (i + k)) * v ^ i) := by
  let u : B := ∑ i ∈ Finset.range (n - k + 1), algebraMap A B (a (i + k)) * v ^ i
  have hsplit : n + 1 = k + (n - k + 1) := by lia
  have hrel : (∑ i ∈ Finset.range k, algebraMap A B (a i) * v ^ i) + v ^ k * u = 0 := by
    rw [← hsum, hsplit, Finset.sum_range_add]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_comm k i, pow_add]
    ring
  have hvk : v ^ k * u = -∑ i ∈ Finset.range k, algebraMap A B (a i) * v ^ i :=
    eq_neg_of_add_eq_zero_right hrel
  let U : Submodule A B := Submodule.span A (Set.range (fun s : Fin n => v ^ s.val))
  rw [isNIntegral_iff_condC]
  refine ⟨U, (isNGenerated_submodule_iff U).mpr ⟨_, rfl⟩, ?_, ?_⟩
  · exact Submodule.subset_span ⟨⟨0, hn⟩, by simp⟩
  · intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨s, rfl⟩
      rcases lt_or_ge s.val k with hsk | hsk
      · have hus : u * v ^ s.val =
            ∑ i ∈ Finset.range (n - k + 1), algebraMap A B (a (i + k)) * v ^ (i + s.val) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_assoc, pow_add]
        rw [hus]
        refine Submodule.sum_mem _ fun i hi => ?_
        have hi' : i < n - k + 1 := Finset.mem_range.mp hi
        have his : i + s.val < n := by lia
        rw [← Algebra.smul_def]
        exact U.smul_mem _ (Submodule.subset_span ⟨⟨i + s.val, his⟩, rfl⟩)
      · have hsplit_s : v ^ s.val = v ^ k * v ^ (s.val - k) := by
          rw [← pow_add, Nat.add_sub_cancel' hsk]
        have hus : u * v ^ s.val =
            -∑ i ∈ Finset.range k, algebraMap A B (a i) * v ^ (i + (s.val - k)) := by
          calc
            u * v ^ s.val = (v ^ k * u) * v ^ (s.val - k) := by
              rw [hsplit_s]
              ring
            _ = (-∑ i ∈ Finset.range k, algebraMap A B (a i) * v ^ i) * v ^ (s.val - k) := by
              rw [hvk]
            _ = -∑ i ∈ Finset.range k, algebraMap A B (a i) * v ^ (i + (s.val - k)) := by
              rw [neg_mul, Finset.sum_mul]
              congr 1
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [mul_assoc, pow_add]
        rw [hus]
        refine U.neg_mem (Submodule.sum_mem _ fun i hi => ?_)
        have hi' : i < k := Finset.mem_range.mp hi
        have his : i + (s.val - k) < n := by
          have := s.isLt
          lia
        rw [← Algebra.smul_def]
        exact U.smul_mem _ (Submodule.subset_span ⟨⟨i + (s.val - k), his⟩, rfl⟩)
    · rw [mul_zero]
      exact U.zero_mem
    · intro x y _ _ hxU hyU
      rw [mul_add]
      exact U.add_mem hxU hyU
    · intro r x _ hxU
      rw [Algebra.smul_def, mul_left_comm, ← Algebra.smul_def]
      exact U.smul_mem r hxU

/-- If `u` is simultaneously a polynomial in `v` of degree `≤ α` and `u * v ^ β` is a
polynomial in `v` of degree `≤ β` (more precisely, a reverse polynomial in `v` with `0 < α + β`),
then `u` is `(α + β)`-integral over `A`. -/
theorem corollary3 {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    {α β : ℕ} (hpos : 0 < α + β) {u v : B} {s t : ℕ → A}
    (hs : ∑ i ∈ Finset.range (α + 1), algebraMap A B (s i) * v ^ i = u)
    (ht : ∑ i ∈ Finset.range (β + 1), algebraMap A B (t i) * v ^ (β - i) = u * v ^ β) :
    IsNIntegral A B (α + β) u := by
  let a : ℕ → A := fun i => if i < β then t (β - i) else if i = β then t 0 - s 0 else -s (i - β)
  have hlow : (∑ i ∈ Finset.range β, algebraMap A B (a i) * v ^ i) +
      algebraMap A B (t 0) * v ^ β = u * v ^ β := by
    have hrange : ∑ i ∈ Finset.range β, algebraMap A B (a i) * v ^ i =
        ∑ j ∈ Finset.range β, algebraMap A B (t (j + 1)) * v ^ (β - (j + 1)) := by
      have ha_eq : ∑ i ∈ Finset.range β, algebraMap A B (a i) * v ^ i =
          ∑ i ∈ Finset.range β, algebraMap A B (t (β - i)) * v ^ i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i < β := Finset.mem_range.mp hi
        simp [a, hi']
      rw [ha_eq, ← Finset.sum_range_reflect (fun i => algebraMap A B (t (β - i)) * v ^ i) β]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < β := Finset.mem_range.mp hj
      have hsub1 : β - (β - 1 - j) = j + 1 := by lia
      have hsub2 : β - 1 - j = β - (j + 1) := by lia
      rw [hsub1, hsub2]
    rw [hrange, ← ht, Finset.sum_range_succ']
    simp [add_comm]
  have hhigh : (∑ i ∈ Finset.range (α + 1), algebraMap A B (a (i + β)) * v ^ i) =
      algebraMap A B (t 0) - u := by
    rw [Finset.sum_range_succ']
    have ha0 : a (0 + β) = t 0 - s 0 := by simp [a]
    have has : ∀ j ∈ Finset.range α, algebraMap A B (a (j + 1 + β)) * v ^ (j + 1) =
        -(algebraMap A B (s (j + 1)) * v ^ (j + 1)) := by
      intro j _
      have hnotlt : ¬ (j + 1 + β < β) := by lia
      have hsub : j + 1 + β - β = j + 1 := by lia
      simp [a, hnotlt, hsub]
    rw [Finset.sum_congr rfl has, Finset.sum_neg_distrib, ha0, pow_zero, mul_one, map_sub]
    have hs' : u = (∑ j ∈ Finset.range α, algebraMap A B (s (j + 1)) * v ^ (j + 1)) +
        algebraMap A B (s 0) := by
      rw [← hs, Finset.sum_range_succ']
      simp
    rw [hs']
    ring
  have hsum : ∑ i ∈ Finset.range (α + β + 1), algebraMap A B (a i) * v ^ i = 0 := by
    have hsplit : α + β + 1 = β + (α + 1) := by lia
    rw [hsplit, Finset.sum_range_add]
    have hshift : (∑ i ∈ Finset.range (α + 1), algebraMap A B (a (β + i)) * v ^ (β + i)) =
        (∑ i ∈ Finset.range (α + 1), algebraMap A B (a (i + β)) * v ^ i) * v ^ β := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [add_comm β i, pow_add]
      ring
    rw [hshift, hhigh]
    calc
      (∑ i ∈ Finset.range β, algebraMap A B (a i) * v ^ i) +
          (algebraMap A B (t 0) - u) * v ^ β
          = ((∑ i ∈ Finset.range β, algebraMap A B (a i) * v ^ i) +
              algebraMap A B (t 0) * v ^ β) - u * v ^ β := by ring
      _ = u * v ^ β - u * v ^ β := by rw [hlow]
      _ = 0 := sub_self _
  have hthm2 := theorem2 hpos hsum (Nat.le_add_left β α)
  have hsub : α + β - β + 1 = α + 1 := by lia
  rw [hsub, hhigh] at hthm2
  have hdiff : IsNIntegral A B (α + β) (u - algebraMap A B (t 0)) := by
    simpa [neg_sub] using cor_neg_int hthm2
  have hsum_int :
      IsNIntegral A B ((α + β) * 1) (algebraMap A B (t 0) + (u - algebraMap A B (t 0))) :=
    theorem5b (theorem5a (t 0)) hdiff
  simpa using hsum_int

/-- If `v` is an invertible element of an `A`-algebra `B`, then every element of
`A[v] ∩ A[v⁻¹]` is integral over `A`. -/
theorem isIntegral_of_mem_adjoin_of_mem_adjoin_inv {A : Type u} {B : Type v}
    [CommRing A] [CommRing B] [Algebra A B] {v : Bˣ} {u : B}
    (hv : u ∈ Algebra.adjoin A {(v : B)}) (hvinv : u ∈ Algebra.adjoin A {(↑(v⁻¹) : B)}) :
    IsIntegral A u := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hv hvinv
  obtain ⟨P, hP⟩ := hv
  obtain ⟨Q, hQ⟩ := hvinv
  let α := P.natDegree + 1
  let β := Q.natDegree + 1
  have hpos : 0 < α + β := by positivity
  have hs : ∑ i ∈ Finset.range (α + 1), algebraMap A B (P.coeff i) * (v : B) ^ i = u := by
    have hP' := Polynomial.as_sum_range_C_mul_X_pow' P (Nat.lt_succ_of_le (Nat.le_succ _))
    calc
      ∑ i ∈ Finset.range (α + 1), algebraMap A B (P.coeff i) * (v : B) ^ i
          = aeval (v : B) (∑ i ∈ Finset.range (α + 1), C (P.coeff i) * X ^ i) := by
            simp [aeval_def]
      _ = aeval (v : B) P := by rw [← hP']
      _ = u := hP
  have ht : ∑ i ∈ Finset.range (β + 1), algebraMap A B (Q.coeff i) * (v : B) ^ (β - i) =
      u * (v : B) ^ β := by
    have hQ' := Polynomial.as_sum_range_C_mul_X_pow' Q (Nat.lt_succ_of_le (Nat.le_succ _))
    have hQu : ∑ i ∈ Finset.range (β + 1), algebraMap A B (Q.coeff i) * (↑(v⁻¹) : B) ^ i = u := by
      calc
        ∑ i ∈ Finset.range (β + 1), algebraMap A B (Q.coeff i) * (↑(v⁻¹) : B) ^ i
            = aeval (↑(v⁻¹) : B) (∑ i ∈ Finset.range (β + 1), C (Q.coeff i) * X ^ i) := by
              simp [aeval_def]
        _ = aeval (↑(v⁻¹) : B) Q := by rw [← hQ']
        _ = u := hQ
    calc
      ∑ i ∈ Finset.range (β + 1), algebraMap A B (Q.coeff i) * (v : B) ^ (β - i)
          = ∑ i ∈ Finset.range (β + 1),
              algebraMap A B (Q.coeff i) * ((↑(v⁻¹) : B) ^ i * (v : B) ^ β) := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have hi' : i ≤ β := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            congr 1
            calc
              (v : B) ^ (β - i) = (↑(v⁻¹) : B) ^ i * (v : B) ^ i * (v : B) ^ (β - i) := by
                rw [← mul_pow, Units.inv_mul, one_pow, one_mul]
              _ = (↑(v⁻¹) : B) ^ i * (v : B) ^ β := by
                rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hi']
      _ = (∑ i ∈ Finset.range (β + 1), algebraMap A B (Q.coeff i) * (↑(v⁻¹) : B) ^ i) *
            (v : B) ^ β := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            ring
      _ = u * (v : B) ^ β := by rw [hQu]
  exact isIntegral_iff_exists_isNIntegral.mpr ⟨α + β, corollary3 hpos hs ht⟩

/-- If `u = ∑ i < n, b i * v ^ i` with `0 < n` and `v * u` is `m`-integral over `A`,
then `u` is `(n * m)`-integral over `A`. -/
theorem corollary6 {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    {n m : ℕ} (hn : 0 < n) {v u : B} {b : ℕ → A}
    (hu : u = ∑ i ∈ Finset.range n, algebraMap A B (b i) * v ^ i)
    (hvu : IsNIntegral A B m (v * u)) :
    IsNIntegral A B (n * m) u := by
  let S := Algebra.adjoin A {v * u}
  let vuS : S := ⟨v * u, Algebra.subset_adjoin rfl⟩
  let a : ℕ → S := fun i => if i = 0 then -vuS else algebraMap A S (b (i - 1))
  have hsum : ∑ i ∈ Finset.range (n + 1), algebraMap S B (a i) * v ^ i = 0 := by
    rw [Finset.sum_range_succ']
    have ha0 : algebraMap S B (a 0) * v ^ 0 = -(v * u) := by
      simp [a, vuS]
    have hsucc : ∑ j ∈ Finset.range n, algebraMap S B (a (j + 1)) * v ^ (j + 1) = u * v := by
      calc
        ∑ j ∈ Finset.range n, algebraMap S B (a (j + 1)) * v ^ (j + 1)
            = ∑ j ∈ Finset.range n, (algebraMap A B (b j) * v ^ j) * v := by
              refine Finset.sum_congr rfl fun j _ => ?_
              have hcomp : algebraMap S B (algebraMap A S (b j)) = algebraMap A B (b j) := rfl
              simp [a, hcomp, pow_succ, mul_assoc]
        _ = (∑ j ∈ Finset.range n, algebraMap A B (b j) * v ^ j) * v :=
              (Finset.sum_mul _ _ _).symm
        _ = u * v := by rw [← hu]
    rw [ha0, hsucc]
    ring
  have hthm2 : IsNIntegral S B n
      (∑ i ∈ Finset.range (n - 1 + 1), algebraMap S B (a (i + 1)) * v ^ i) :=
    theorem2 hn hsum hn
  have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have huS : ∑ i ∈ Finset.range (n - 1 + 1), algebraMap S B (a (i + 1)) * v ^ i = u := by
    rw [hn1, hu]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hcomp : algebraMap S B (algebraMap A S (b i)) = algebraMap A B (b i) := rfl
    simp [a, hcomp]
  rw [huS] at hthm2
  exact theorem4 hvu hthm2

end FurtherConsequences

/-! ## Erratum counterexample and concrete benchmarks -/

section ErrataAndBenchmarks

/-- If `v` has right inverse `vInv` in `B` and `vInv = ∑ i < n, b i * v ^ i` for some `0 < n`,
then `vInv` (rather than `v`) is `n`-integral over `A`. -/
theorem isNIntegral_inv_of_inv_mem_adjoin {A : Type u} {B : Type v} [CommRing A] [CommRing B]
    [Algebra A B] {v vInv : B} (hv : v * vInv = 1) {n : ℕ} (hn : 0 < n) {b : ℕ → A}
    (hb : vInv = ∑ i ∈ Finset.range n, algebraMap A B (b i) * v ^ i) :
    IsNIntegral A B n vInv := by
  have h1 : IsNIntegral A B 1 (v * vInv) := by
    rw [hv, ← map_one (algebraMap A B)]
    exact theorem5a 1
  simpa using corollary6 hn hb h1

/-- If `v` is invertible in `B` and `v⁻¹ ∈ A[v]`, then `v⁻¹` is integral over `A`. -/
theorem isIntegral_inv_of_inv_mem_adjoin {A : Type u} {B : Type v} [CommRing A] [CommRing B]
    [Algebra A B] {v : Bˣ} (hmem : (↑(v⁻¹) : B) ∈ Algebra.adjoin A {(v : B)}) :
    IsIntegral A (↑(v⁻¹) : B) := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨P, hP⟩ := hmem
  let n := P.natDegree + 1
  have hb : (↑(v⁻¹) : B) = ∑ i ∈ Finset.range n, algebraMap A B (P.coeff i) * (v : B) ^ i := by
    have hP' := Polynomial.as_sum_range_C_mul_X_pow' P (Nat.lt_succ_self P.natDegree)
    calc
      (↑(v⁻¹) : B) = aeval (v : B) P := hP.symm
      _ = aeval (v : B) (∑ i ∈ Finset.range n, C (P.coeff i) * X ^ i) := by rw [← hP']
      _ = ∑ i ∈ Finset.range n, algebraMap A B (P.coeff i) * (v : B) ^ i := by
            simp [aeval_def]
  exact isIntegral_iff_exists_isNIntegral.mpr
    ⟨n, isNIntegral_inv_of_inv_mem_adjoin v.mul_inv (Nat.succ_pos _) hb⟩

/-- In `B = ℚ` over `A = ℤ`, `(1 / 2 : ℚ)⁻¹ = 2` is `1`-integral over `ℤ` via
`isNIntegral_inv_of_inv_mem_adjoin`. -/
theorem isNIntegral_half_inv_int_rat :
    IsNIntegral ℤ ℚ 1 (1 / 2 : ℚ)⁻¹ := by
  have hv : (1 / 2 : ℚ) * (1 / 2 : ℚ)⁻¹ = 1 := by norm_num
  have hb : (1 / 2 : ℚ)⁻¹ = ∑ i ∈ Finset.range 1, algebraMap ℤ ℚ ((fun _ => (2 : ℤ)) i) *
      (1 / 2 : ℚ) ^ i := by norm_num
  exact isNIntegral_inv_of_inv_mem_adjoin hv Nat.one_pos hb

/-- In `B = ℚ` over `A = ℤ`, `(1 / 2 : ℚ)⁻¹` is integral over `ℤ`. -/
theorem isIntegral_half_inv_int_rat :
    IsIntegral ℤ (1 / 2 : ℚ)⁻¹ :=
  isIntegral_iff_exists_isNIntegral.mpr ⟨1, isNIntegral_half_inv_int_rat⟩

/-- Counterexample showing that an invertible element `v = 1 / 2 ∈ ℚ` can satisfy
`v⁻¹ ∈ ℤ[v]` while `v` itself is not integral over `ℤ`. -/
theorem not_isIntegral_half_int_rat :
    (1 / 2 : ℚ)⁻¹ ∈ Algebra.adjoin ℤ {(1 / 2 : ℚ)} ∧ ¬ IsIntegral ℤ (1 / 2 : ℚ) := by
  refine ⟨?_, ?_⟩
  · have h2 : (1 / 2 : ℚ)⁻¹ = algebraMap ℤ ℚ 2 := by norm_num
    rw [h2]
    exact (Algebra.adjoin ℤ {(1 / 2 : ℚ)}).algebraMap_mem 2
  · intro hint
    obtain ⟨n, hni⟩ := isIntegral_iff_exists_isNIntegral.mp hint
    obtain ⟨P, hP, hPr⟩ := hni
    obtain ⟨a, rfl⟩ := isMonicOfFormalDegree_iff_exists_coeffs.mp hP
    have hrel : (1 / 2 : ℚ) ^ n + ∑ k : Fin n, (a k : ℚ) * (1 / 2 : ℚ) ^ k.val = 0 := by
      simp only [aeval_def, eval₂_add, eval₂_finsetSum, eval₂_pow, eval₂_X, eval₂_mul, eval₂_C]
        at hPr
      simpa using hPr
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num at hrel
    · have hq : ((1 : ℤ) + ∑ k : Fin n, a k * (2 : ℤ) ^ (n - k.val) : ℤ) = (0 : ℤ) := by
        have hmul : ((1 / 2 : ℚ) ^ n + ∑ k : Fin n, (a k : ℚ) * (1 / 2 : ℚ) ^ k.val) *
            (2 : ℚ) ^ n = 0 := by
          rw [hrel, zero_mul]
        have hcast : (((1 : ℤ) + ∑ k : Fin n, a k * (2 : ℤ) ^ (n - k.val) : ℤ) : ℚ) = 0 := by
          push_cast
          rw [← hmul, add_mul, Finset.sum_mul]
          congr 1
          · rw [← mul_pow]
            norm_num
          · refine Finset.sum_congr rfl fun k _ => ?_
            have hpow : (1 / 2 : ℚ) ^ k.val * (2 : ℚ) ^ n = (2 : ℚ) ^ (n - k.val) := by
              have hle : k.val ≤ n := k.isLt.le
              calc
                (1 / 2 : ℚ) ^ k.val * (2 : ℚ) ^ n
                    = (1 / 2 : ℚ) ^ k.val * ((2 : ℚ) ^ k.val * (2 : ℚ) ^ (n - k.val)) := by
                      rw [← pow_add, Nat.add_sub_cancel' hle]
                _ = ((1 / 2 : ℚ) * 2) ^ k.val * (2 : ℚ) ^ (n - k.val) := by
                      rw [← mul_assoc, ← mul_pow]
                _ = (2 : ℚ) ^ (n - k.val) := by norm_num
            rw [mul_assoc, hpow]
        exact Int.cast_injective hcast
      have hdvd : (2 : ℤ) ∣ ∑ k : Fin n, a k * (2 : ℤ) ^ (n - k.val) := by
        refine Finset.dvd_sum fun k _ => dvd_mul_of_dvd_right ?_ _
        exact dvd_pow_self 2 (Nat.sub_ne_zero_iff_lt.mpr k.isLt)
      have hsub : (1 : ℤ) =
          (1 + ∑ k : Fin n, a k * (2 : ℤ) ^ (n - k.val)) -
            ∑ k : Fin n, a k * (2 : ℤ) ^ (n - k.val) := by ring
      have h1 : (2 : ℤ) ∣ (1 : ℤ) := by
        rw [hsub, hq, zero_sub]
        exact dvd_neg.mpr hdvd
      omega

/-- Complete counterexample witnessing the invertibility and adjoin-membership hypotheses:
`1 / 2 : ℚ` is a unit with `(1 / 2)⁻¹ ∈ ℤ[1 / 2]` and `(1 / 2)⁻¹` integral over `ℤ`,
while `1 / 2` itself is not integral over `ℤ`. -/
theorem erratum_folklore_counterexample :
    IsUnit (1 / 2 : ℚ) ∧ (1 / 2 : ℚ)⁻¹ ∈ Algebra.adjoin ℤ {(1 / 2 : ℚ)} ∧
      IsIntegral ℤ (1 / 2 : ℚ)⁻¹ ∧ ¬ IsIntegral ℤ (1 / 2 : ℚ) :=
  ⟨by norm_num, not_isIntegral_half_int_rat.1, isIntegral_half_inv_int_rat,
    not_isIntegral_half_int_rat.2⟩

/-- Non-vacuity benchmark: `√2 : ℤ√2` is `2`-integral over `ℤ`. -/
theorem isNIntegral_sqrtd_two : IsNIntegral ℤ (ℤ√2) 2 Zsqrtd.sqrtd := by
  refine ⟨X ^ 2 - C 2, ⟨?_, ?_⟩, ?_⟩
  · exact (natDegree_sub_le _ _).trans (max_le (natDegree_X_pow_le 2) (by simp))
  · simp [coeff_X_pow]
  · simp only [aeval_def, eval₂_sub, eval₂_pow, eval₂_X]
    ext <;> simp [sq]

/-- Non-vacuity benchmark: `1 + √2 : ℤ√2` is `2`-integral over `ℤ` via `theorem5a` and
`theorem5b`. -/
theorem isNIntegral_one_add_sqrtd_two : IsNIntegral ℤ (ℤ√2) 2 (1 + Zsqrtd.sqrtd) := by
  have h1 : IsNIntegral ℤ (ℤ√2) 1 (algebraMap ℤ (ℤ√2) 1) := theorem5a 1
  have hsum := theorem5b h1 isNIntegral_sqrtd_two
  simpa using hsum

/-- Non-vacuity benchmark: `2 * √2 : ℤ√2` is `2`-integral over `ℤ` via `theorem5a` and
`theorem5c`. -/
theorem isNIntegral_two_mul_sqrtd_two : IsNIntegral ℤ (ℤ√2) 2 (2 * Zsqrtd.sqrtd) := by
  have h2 : IsNIntegral ℤ (ℤ√2) 1 (algebraMap ℤ (ℤ√2) 2) := theorem5a 2
  have hprod := theorem5c h2 isNIntegral_sqrtd_two
  simpa using hprod

end ErrataAndBenchmarks

end Papers.arxiv_1907_06125

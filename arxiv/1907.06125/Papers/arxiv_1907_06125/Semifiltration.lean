module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, "Integrality over ideal
   semifiltrations", arXiv:1907.06125v1 (2019-07-13), https://arxiv.org/abs/1907.06125v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied.
   See README.md.
-/

public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Operations
public import Papers.arxiv_1907_06125.RingIntegrality
public import TauCeti.RingTheory.GradedAlgebra.CoeffSubalgebra.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.Tactic.Ring

/-!
# Integrality over ideal semifiltrations (§2)

This file formalizes Section 2 (`integrality-merged.tex`, lines 1946–3010) of Darij Grinberg's
paper *"Integrality over ideal semifiltrations"* (`arXiv:1907.06125v1`, 2019-07-13), under
standard Lean axioms.

## Main declarations

- `IsIdealSemifiltration`: ideal semifiltrations of a commutative ring `A` (Definition 2.1), with
  `_def`/`_iff`, the `SetLike.GradedMonoid` bridge `isIdealSemifiltration_gradedMonoid`, and the
  examples `isIdealSemifiltration_pow` (`I ^ ρ`) and `isIdealSemifiltration_const_succ`
  (`(A, I, I, ...)`), matching Example 2.2.
- `IsNIntegralOver`: `n`-integrality over an ideal semifiltration (Definition 2.3), with
  `_def`/`_iff`, polynomial formulation `isNIntegralOver_iff_exists_poly`,
  `isNIntegral_of_isNIntegralOver` (Proposition 2.4), and nilpotency characterization
  `isNIntegralOver_bot_pow_iff` (Proposition 2.5).
- `polyAlgebraOverBase`, `reesPolyAlgebra`: named polynomial algebra structures avoiding
  `A = B` typeclass diamonds (Definition 2.6, Remark 2.9).
- `semifiltrationReesAlgebra`, `lem_rees_mult`: Rees algebra of an ideal semifiltration realized
  via `TauCeti.coeffSubalgebra`, together with the `iSup` decomposition and multiplicative
  closure (Definition 2.7, Lemma 2.8).
- `polyGrade`, `instPolyGradedAlgebra`, `semifiltrationReesAlgebra_isHomogeneous`,
  `gradedSubalgebraCoeffIdeal`, `gradedSubalgebraCoeffIdeal_isIdealSemifiltration`, and
  `idealSemifiltrationEquivGradedSubalgebra`: bijection between ideal semifiltrations of `A` and
  graded `A`-subalgebras of `A[X]` (Proposition 2.10).
- `theorem7`, `theorem8a`, `theorem8b`, `lem_I`, `theorem8c`, `lem_J`, `lem_K`, `theorem9a`,
  `theorem9b`, and `semifiltrationReesAlgebra_adjoin_eq_adjoin`: reduction to ring integrality,
  base-ideal characterization in degree `1`, closure under sums and products, base change, and
  transitivity over `(A[v], (I_ρ A[v]))` (Theorems 2.11–2.14, Lemma 2.15, Theorem 2.16,
  Lemmas 2.18–2.19).

## Source correspondence

Formalized from `integrality-merged.tex` (`arXiv:1907.06125v1`), lines 1946–3010:
- §2.1 (Definition 2.1, Example 2.2, Definition 2.3, Propositions 2.4–2.5):
  `IsIdealSemifiltration`, `isIdealSemifiltration_pow`,
  `isIdealSemifiltration_const_succ`, `IsNIntegralOver`, `isNIntegral_of_isNIntegralOver`,
  `isNIntegralOver_bot_pow_iff`.
- §2.2 (Definitions 2.6–2.7, Lemma 2.8, Remark 2.9, Proposition 2.10):
  `polyAlgebraOverBase`, `semifiltrationReesAlgebra`, `lem_rees_mult`, `reesPolyAlgebra`,
  `polyGrade`, `semifiltrationReesAlgebra_isHomogeneous`, `gradedSubalgebraCoeffIdeal`,
  `idealSemifiltrationEquivGradedSubalgebra`.
- §2.3 (Theorems 2.11–2.14, Lemma 2.15):
  `theorem7`, `theorem8a`, `theorem8b`, `lem_I`, `theorem8c`.
- §2.4 (Theorem 2.16, Convention 2.17, Lemmas 2.18–2.19):
  `lem_J`, `lem_K`, `semifiltrationReesAlgebra_adjoin_eq_adjoin`, `theorem9a`, `theorem9b`.

## Formalization notes

See `README.md` (`## Formalization Notes`). No discrepancies were found in Section 2.
-/

@[expose] public section

namespace Papers.arxiv_1907_06125

open Polynomial DirectSum

universe u v w

/-! ## Section 2.1: Ideal semifiltrations and integrality over them -/

section IdealSemifiltrations

/-- An ideal semifiltration of a commutative ring `A` is a sequence `(I ρ)` of ideals of `A`
satisfying `I 0 = ⊤` and `I a * I b ≤ I (a + b)` for all `a, b : ℕ`. -/
class IsIdealSemifiltration {A : Type*} [CommRing A] (I : ℕ → Ideal A) : Prop where
  /-- The degree-zero ideal equals the full ring. -/
  zero_eq_top : I 0 = ⊤
  /-- Ideal multiplication adds degrees up to inclusion. -/
  mul_le : ∀ a b : ℕ, I a * I b ≤ I (a + b)

/-- Unfolding equivalence for `IsIdealSemifiltration`. -/
theorem isIdealSemifiltration_def {A : Type*} [CommRing A] {I : ℕ → Ideal A} :
    IsIdealSemifiltration I ↔ I 0 = ⊤ ∧ ∀ a b : ℕ, I a * I b ≤ I (a + b) :=
  ⟨fun h => ⟨h.zero_eq_top, h.mul_le⟩, fun ⟨h0, hm⟩ => ⟨h0, hm⟩⟩

/-- Characterization of `IsIdealSemifiltration`. -/
@[simp, grind =]
theorem isIdealSemifiltration_iff {A : Type*} [CommRing A] {I : ℕ → Ideal A} :
    IsIdealSemifiltration I ↔ I 0 = ⊤ ∧ ∀ a b : ℕ, I a * I b ≤ I (a + b) :=
  isIdealSemifiltration_def

/-- An ideal semifiltration induces a `SetLike.GradedMonoid` structure on the corresponding
family of `A`-submodules `fun n ↦ (I n : Submodule A A)`. -/
theorem isIdealSemifiltration_gradedMonoid {A : Type*} [CommRing A] (I : ℕ → Ideal A)
    (hI : IsIdealSemifiltration I) :
    SetLike.GradedMonoid (fun n ↦ (I n : Submodule A A)) where
  one_mem := by
    change (1 : A) ∈ I 0
    rw [hI.zero_eq_top]
    exact Submodule.mem_top
  mul_mem {i j a b} ha hb := by
    change a * b ∈ I (i + j)
    exact hI.mul_le i j (Ideal.mul_mem_mul ha hb)

/-- Typeclass bridge exposing `SetLike.GradedMonoid` for any `IsIdealSemifiltration`. -/
instance (priority := low) IsIdealSemifiltration.instGradedMonoid {A : Type*} [CommRing A]
    (I : ℕ → Ideal A) [hI : IsIdealSemifiltration I] :
    SetLike.GradedMonoid (fun n ↦ (I n : Submodule A A)) :=
  isIdealSemifiltration_gradedMonoid I hI

/-- The sequence of powers `(I ^ ρ)` of an ideal `I` is an ideal semifiltration. -/
theorem isIdealSemifiltration_pow {A : Type*} [CommRing A] (I : Ideal A) :
    IsIdealSemifiltration (fun ρ ↦ I ^ ρ) where
  zero_eq_top := by simp
  mul_le a b := by rw [← pow_add]

/-- The sequence `(⊤, I, I, ...)` obtained by placing `⊤` at index `0` and an ideal `I` at
all positive indices is an ideal semifiltration. -/
theorem isIdealSemifiltration_const_succ {A : Type*} [CommRing A] (I : Ideal A) :
    IsIdealSemifiltration (fun ρ ↦ if ρ = 0 then ⊤ else I) where
  zero_eq_top := by simp
  mul_le a b := by
    by_cases ha : a = 0 <;> by_cases hb : b = 0
    · simp [ha, hb]
    · simp [ha, hb]
    · simp [ha, hb]
    · rw [ite_eq_right_iff.mpr fun h => absurd h ha, ite_eq_right_iff.mpr fun h => absurd h hb,
        ite_eq_right_iff.mpr fun h => absurd (Nat.add_eq_zero_iff.mp h).1 ha]
      exact Ideal.mul_le_left

/-- An element `u : B` of an `A`-algebra `B` is `n`-integral over `(A, I)` if there exist
`a 0, ..., a n : A` with `a n = 1`, `a i ∈ I (n - i)` for `i ≤ n`, and
`∑ k ≤ n, algebraMap A B (a k) * u ^ k = 0`. -/
def IsNIntegralOver (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B]
    (I : ℕ → Ideal A) (n : ℕ) (u : B) : Prop :=
  ∃ a : ℕ → A,
    ∑ k ∈ Finset.range (n + 1), algebraMap A B (a k) * u ^ k = 0 ∧
      a n = 1 ∧ ∀ i ≤ n, a i ∈ I (n - i)

/-- Unfolding equivalence for `IsNIntegralOver`. -/
theorem isNIntegralOver_def {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    {I : ℕ → Ideal A} {n : ℕ} {u : B} :
    IsNIntegralOver A B I n u ↔
      ∃ a : ℕ → A,
        ∑ k ∈ Finset.range (n + 1), algebraMap A B (a k) * u ^ k = 0 ∧
          a n = 1 ∧ ∀ i ≤ n, a i ∈ I (n - i) :=
  Iff.rfl

/-- Characterization of `IsNIntegralOver`. -/
@[simp, grind =]
theorem isNIntegralOver_iff {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    {I : ℕ → Ideal A} {n : ℕ} {u : B} :
    IsNIntegralOver A B I n u ↔
      ∃ a : ℕ → A,
        ∑ k ∈ Finset.range (n + 1), algebraMap A B (a k) * u ^ k = 0 ∧
          a n = 1 ∧ ∀ i ≤ n, a i ∈ I (n - i) :=
  Iff.rfl

/-- Characterization of `IsNIntegralOver` in terms of a polynomial `P : A[X]` that is monic
of formal degree `n`, annihilates `u`, and satisfies `P.coeff i ∈ I (n - i)` for `i ≤ n`. -/
theorem isNIntegralOver_iff_exists_poly {A : Type u} {B : Type v} [CommRing A] [CommRing B]
    [Algebra A B] {I : ℕ → Ideal A} {n : ℕ} {u : B} :
    IsNIntegralOver A B I n u ↔
      ∃ P : A[X], IsMonicOfFormalDegree P n ∧ Polynomial.aeval u P = 0 ∧
        ∀ i ≤ n, P.coeff i ∈ I (n - i) := by
  constructor
  · rintro ⟨a, hsum, han, ha⟩
    let P : A[X] := ∑ k ∈ Finset.range (n + 1), C (a k) * X ^ k
    have hP_deg : P.natDegree ≤ n := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
      exact (natDegree_C_mul_X_pow_le (a k) k).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    have hP_coeff : ∀ i ≤ n, P.coeff i = a i := by
      intro i hi
      dsimp only [P]
      rw [finsetSum_coeff]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki
        rw [coeff_C_mul_X_pow, ite_eq_right_iff]
        intro hik
        exact absurd hik.symm hki
      · intro hi'
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) hi'
    refine ⟨P, ⟨hP_deg, (hP_coeff n le_rfl).trans han⟩, ?_, ?_⟩
    · simpa [P, aeval_def, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X] using hsum
    · intro i hi
      rw [hP_coeff i hi]
      exact ha i hi
  · rintro ⟨P, hP, hPu, hcoeff⟩
    refine ⟨fun i => P.coeff i, ?_, hP.2, hcoeff⟩
    have hPsum := Polynomial.as_sum_range_C_mul_X_pow' P (Nat.lt_succ_of_le hP.1)
    have hev : aeval u (∑ k ∈ Finset.range (n + 1), C (P.coeff k) * X ^ k) = 0 := by
      rw [← Nat.succ_eq_add_one, ← hPsum]
      exact hPu
    simpa [aeval_def, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X] using hev

/-- Nilpotency is `n`-integrality over the powers of the zero ideal: `u : A` is `n`-integral
over `(A, fun ρ ↦ (⊥ : Ideal A) ^ ρ)` if and only if `u ^ n = 0`. -/
theorem isNIntegralOver_bot_pow_iff {A : Type u} [CommRing A] {n : ℕ} {u : A} :
    IsNIntegralOver A A (fun ρ ↦ (⊥ : Ideal A) ^ ρ) n u ↔ u ^ n = 0 := by
  constructor
  · rintro ⟨a, hsum, han, ha⟩
    have hlt : ∀ k < n, a k = 0 := by
      intro k hk
      have hkmem := ha k hk.le
      dsimp only at hkmem
      have hne : n - k ≠ 0 := Nat.sub_ne_zero_of_lt hk
      rw [Submodule.bot_pow hne, Submodule.mem_bot] at hkmem
      exact hkmem
    rw [Finset.sum_range_succ] at hsum
    have hzero : (∑ k ∈ Finset.range n, algebraMap A A (a k) * u ^ k) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [hlt k (Finset.mem_range.mp hk), map_zero, zero_mul]
    rw [hzero, zero_add, han, map_one, one_mul] at hsum
    exact hsum
  · intro hun
    refine ⟨fun k => if k = n then 1 else 0, ?_, by simp, ?_⟩
    · rw [Finset.sum_range_succ]
      have hzero :
          (∑ k ∈ Finset.range n, algebraMap A A (if k = n then 1 else 0) * u ^ k) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hne : k ≠ n := (Finset.mem_range.mp hk).ne
        simp [hne]
      rw [hzero, zero_add]
      simpa using hun
    · intro i _
      dsimp only
      split_ifs with hi
      · subst hi
        simp
      · simp

end IdealSemifiltrations

/-! ## Section 2.2: Polynomial rings, Rees algebras, and graded subalgebras -/

section ReesAndGrading

/-- The canonical `A[X]`-algebra structure on `B[X]` induced by `Algebra A B` via coefficientwise
mapping. Kept as a named definition rather than a global instance to avoid diamonds when
`A = B`. -/
@[instance_reducible]
noncomputable def polyAlgebraOverBase (A : Type u) (B : Type v) [CommRing A] [CommRing B]
    [Algebra A B] : Algebra A[X] B[X] :=
  (Polynomial.mapRingHom (algebraMap A B)).toAlgebra

/-- The `algebraMap` of `polyAlgebraOverBase A B` acts by coefficientwise mapping. -/
@[simp]
theorem polyAlgebraOverBase_algebraMap_apply (A : Type u) (B : Type v) [CommRing A] [CommRing B]
    [Algebra A B] (p : A[X]) :
    let := polyAlgebraOverBase A B
    algebraMap A[X] B[X] p = p.map (algebraMap A B) :=
  rfl

/-- Scalar multiplication in `polyAlgebraOverBase A B` is multiplication after mapping
coefficients. -/
theorem polyAlgebraOverBase_smul_def (A : Type u) (B : Type v) [CommRing A] [CommRing B]
    [Algebra A B] (p : A[X]) (q : B[X]) :
    let := polyAlgebraOverBase A B
    p • q = p.map (algebraMap A B) * q :=
  rfl

/-- Scalar tower `A → A[X] → B[X]` for `polyAlgebraOverBase`. -/
theorem polyAlgebraOverBase_isScalarTower (A : Type u) (B : Type v) [CommRing A] [CommRing B]
    [Algebra A B] :
    @IsScalarTower A A[X] B[X] _ (polyAlgebraOverBase A B).toSMul _ := by
  let := polyAlgebraOverBase A B
  refine IsScalarTower.of_algebraMap_eq fun r => ?_
  simp [Polynomial.algebraMap_apply]

/-- The Rees algebra `A[(I_ρ) * Y]` of an ideal semifiltration `I`, realized inside `A[X]` via
`TauCeti.coeffSubalgebra`. -/
noncomputable def semifiltrationReesAlgebra {A : Type*} [CommRing A] (I : ℕ → Ideal A)
    (hI : IsIdealSemifiltration I) : Subalgebra A A[X] :=
  @TauCeti.coeffSubalgebra A A _ _ _ (fun n ↦ (I n : Submodule A A))
    (isIdealSemifiltration_gradedMonoid I hI)

/-- Membership in `semifiltrationReesAlgebra` means every `n`-th coefficient lies in `I n`. -/
@[simp]
theorem mem_semifiltrationReesAlgebra_iff {A : Type*} [CommRing A] (I : ℕ → Ideal A)
    (hI : IsIdealSemifiltration I) {f : A[X]} :
    f ∈ semifiltrationReesAlgebra I hI ↔ ∀ n : ℕ, f.coeff n ∈ I n :=
  @TauCeti.mem_coeffSubalgebra_iff A A _ _ _ (fun n ↦ (I n : Submodule A A))
    (isIdealSemifiltration_gradedMonoid I hI) f

/-- A monomial `Polynomial.monomial n a` lies in `semifiltrationReesAlgebra I hI` if and only
if `a ∈ I n`. -/
theorem monomial_mem_semifiltrationReesAlgebra_iff {A : Type*} [CommRing A] (I : ℕ → Ideal A)
    (hI : IsIdealSemifiltration I) {n : ℕ} {a : A} :
    Polynomial.monomial n a ∈ semifiltrationReesAlgebra I hI ↔ a ∈ I n :=
  @TauCeti.monomial_mem_coeffSubalgebra_iff A A _ _ _ (fun k ↦ (I k : Submodule A A))
    (isIdealSemifiltration_gradedMonoid I hI) n a

/-- As an `A`-submodule of `A[X]`, `semifiltrationReesAlgebra I hI` is the supremum of the
graded pieces `I i · X ^ i`. -/
theorem semifiltrationReesAlgebra_toSubmodule_eq_iSup {A : Type*} [CommRing A] (I : ℕ → Ideal A)
    (hI : IsIdealSemifiltration I) :
    (semifiltrationReesAlgebra I hI).toSubmodule =
      ⨆ i : ℕ, Submodule.map ((Polynomial.monomial i).restrictScalars A) (I i : Submodule A A) := by
  apply le_antisymm
  · intro f hf
    rw [Subalgebra.mem_toSubmodule, mem_semifiltrationReesAlgebra_iff] at hf
    rw [f.as_sum_support]
    refine Submodule.sum_mem _ fun i _ => ?_
    refine Submodule.mem_iSup_of_mem i ?_
    exact ⟨f.coeff i, hf i, rfl⟩
  · refine iSup_le fun i => ?_
    rintro _ ⟨a, ha, rfl⟩
    exact (monomial_mem_semifiltrationReesAlgebra_iff I hI).mpr ha

/-- The `A`-submodule `⨆ i, I i · X ^ i` is closed under `1` and multiplication. -/
theorem lem_rees_mult {A : Type*} [CommRing A] (I : ℕ → Ideal A)
    (hI : IsIdealSemifiltration I) :
    (1 : A[X]) ∈
        (⨆ i : ℕ,
          Submodule.map ((Polynomial.monomial i).restrictScalars A) (I i : Submodule A A)) ∧
      (⨆ i : ℕ,
          Submodule.map ((Polynomial.monomial i).restrictScalars A) (I i : Submodule A A)) *
          (⨆ i : ℕ,
            Submodule.map ((Polynomial.monomial i).restrictScalars A) (I i : Submodule A A)) ≤
        ⨆ i : ℕ,
          Submodule.map ((Polynomial.monomial i).restrictScalars A) (I i : Submodule A A) := by
  refine ⟨?_, ?_⟩
  · refine Submodule.mem_iSup_of_mem 0 ?_
    refine ⟨1, ?_, by simp [monomial_zero_left]⟩
    change (1 : A) ∈ I 0
    rw [hI.zero_eq_top]
    exact Submodule.mem_top
  · rw [Submodule.iSup_mul]
    refine iSup_le fun i => ?_
    rw [Submodule.mul_iSup]
    refine iSup_le fun j => ?_
    refine Submodule.mul_le.mpr ?_
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    refine Submodule.mem_iSup_of_mem (i + j) ?_
    refine ⟨a * b, hI.mul_le i j (Ideal.mul_mem_mul ha hb), ?_⟩
    simp [monomial_mul_monomial]

/-- The `semifiltrationReesAlgebra I hI`-algebra structure on `B[X]`. Kept as a named
definition rather than a global instance to avoid typeclass diamonds. -/
@[instance_reducible]
noncomputable def reesPolyAlgebra (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B]
    (I : ℕ → Ideal A) (hI : IsIdealSemifiltration I) :
    Algebra (semifiltrationReesAlgebra I hI) B[X] :=
  ((Polynomial.mapRingHom (algebraMap A B)).comp
    (semifiltrationReesAlgebra I hI).val.toRingHom).toAlgebra

/-- The `algebraMap` of `reesPolyAlgebra A B I hI` maps coefficients via `algebraMap A B`. -/
theorem reesPolyAlgebra_algebraMap_apply (A : Type u) (B : Type v) [CommRing A] [CommRing B]
    [Algebra A B] (I : ℕ → Ideal A) (hI : IsIdealSemifiltration I)
    (p : semifiltrationReesAlgebra I hI) :
    let := reesPolyAlgebra A B I hI
    algebraMap (semifiltrationReesAlgebra I hI) B[X] p = (p : A[X]).map (algebraMap A B) :=
  rfl

/-- Scalar multiplication in `reesPolyAlgebra A B I hI` is multiplication after coefficientwise
mapping. -/
theorem reesPolyAlgebra_smul_def (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B]
    (I : ℕ → Ideal A) (hI : IsIdealSemifiltration I)
    (p : semifiltrationReesAlgebra I hI) (q : B[X]) :
    let := reesPolyAlgebra A B I hI
    p • q = (p : A[X]).map (algebraMap A B) * q :=
  rfl

/-- Scalar tower `A → semifiltrationReesAlgebra I hI → B[X]` for `reesPolyAlgebra`. -/
theorem reesPolyAlgebra_isScalarTower (A : Type u) (B : Type v) [CommRing A] [CommRing B]
    [Algebra A B] (I : ℕ → Ideal A) (hI : IsIdealSemifiltration I) :
    @IsScalarTower A (semifiltrationReesAlgebra I hI) B[X] _
      (reesPolyAlgebra A B I hI).toSMul _ := by
  let := reesPolyAlgebra A B I hI
  refine IsScalarTower.of_algebraMap_eq fun r => ?_
  simp [reesPolyAlgebra_algebraMap_apply, Polynomial.algebraMap_apply]

/-- Standard degree-`n` homogeneous piece of `A[X]`: the `A`-linear range of
`Polynomial.monomial n`. -/
noncomputable def polyGrade (A : Type*) [CommRing A] (n : ℕ) : Submodule A A[X] :=
  LinearMap.range (Polynomial.monomial n : A →ₗ[A] A[X])

/-- Characterization of membership in `polyGrade A n`. -/
theorem mem_polyGrade_iff {A : Type*} [CommRing A] {n : ℕ} {f : A[X]} :
    f ∈ polyGrade A n ↔ ∃ a : A, Polynomial.monomial n a = f :=
  Iff.rfl

/-- A polynomial lies in `polyGrade A n` if and only if it equals `Polynomial.monomial n` of
its `n`-th coefficient. -/
theorem mem_polyGrade_iff_monomial_coeff {A : Type*} [CommRing A] {n : ℕ} {f : A[X]} :
    f ∈ polyGrade A n ↔ Polynomial.monomial n (f.coeff n) = f := by
  refine ⟨fun ⟨a, ha⟩ => ?_, fun h => ⟨f.coeff n, h⟩⟩
  rw [← ha, coeff_monomial_same]

/-- Multiplicative grading instance on `polyGrade A`. -/
instance instPolyGradeGradedMonoid (A : Type*) [CommRing A] :
    SetLike.GradedMonoid (polyGrade A) where
  one_mem := ⟨1, by simp [monomial_zero_left]⟩
  mul_mem {_ _ _ _} hf hg := by
    obtain ⟨a, rfl⟩ := hf
    obtain ⟨b, rfl⟩ := hg
    exact ⟨a * b, by rw [monomial_mul_monomial]⟩

private noncomputable def polyComponent {A : Type*} [CommRing A] (n : ℕ) (f : A[X]) :
    polyGrade A n :=
  ⟨Polynomial.monomial n (f.coeff n), ⟨f.coeff n, rfl⟩⟩

private theorem polyComponent_add {A : Type*} [CommRing A] (n : ℕ) (f g : A[X]) :
    polyComponent n (f + g) = polyComponent n f + polyComponent n g := by
  ext1
  simp [polyComponent]

private theorem polyComponent_of_mem {A : Type*} [CommRing A] {m n : ℕ} {f : A[X]}
    (hf : f ∈ polyGrade A m) :
    polyComponent n f = if h : m = n then h ▸ ⟨f, hf⟩ else 0 := by
  split_ifs with h
  · subst h
    exact Subtype.ext (mem_polyGrade_iff_monomial_coeff.mp hf)
  · ext1
    obtain ⟨a, rfl⟩ := hf
    change Polynomial.monomial n ((Polynomial.monomial m a).coeff n) = 0
    rw [Polynomial.coeff_monomial_of_ne _ (Ne.symm h), map_zero]

private noncomputable def polyDecomposeAux {A : Type*} [CommRing A] (f : A[X]) :
    ⨁ n, polyGrade A n :=
  ∑ n ∈ f.support, DirectSum.of (fun n => polyGrade A n) n (polyComponent n f)

private theorem polyDecomposeAux_apply {A : Type*} [CommRing A] (f : A[X]) (n : ℕ) :
    polyDecomposeAux f n = polyComponent n f := by
  classical
  rw [polyDecomposeAux, DFinsupp.finsetSum_apply]
  simp_rw [DirectSum.of_apply]
  rw [Finset.sum_dite_eq']
  split_ifs with h
  · rfl
  · ext1
    simp [polyComponent, notMem_support_iff.mp h]

private theorem coe_polyDecomposeAux {A : Type*} [CommRing A] (f : A[X]) :
    DirectSum.coeAddMonoidHom (polyGrade A) (polyDecomposeAux f) = f := by
  rw [polyDecomposeAux, map_sum]
  simp_rw [DirectSum.coeAddMonoidHom_of]
  exact f.as_sum_support.symm

private theorem polyDecomposeAux_coe {A : Type*} [CommRing A] (x : ⨁ n, polyGrade A n) :
    polyDecomposeAux (DirectSum.coeAddMonoidHom (polyGrade A) x) = x := by
  ext n : 1
  rw [polyDecomposeAux_apply]
  induction x using DirectSum.induction_on with
  | zero => ext1; simp [polyComponent]
  | of m y =>
    rw [DirectSum.coeAddMonoidHom_of, polyComponent_of_mem y.2, DirectSum.of_apply]
  | add x y hx hy => rw [map_add, polyComponent_add, hx, hy, DFinsupp.add_apply]

/-- `A[X]` is the internal direct sum of its standard degree pieces `polyGrade A n`. -/
theorem isInternal_polyGrade (A : Type*) [CommRing A] : DirectSum.IsInternal (polyGrade A) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨polyDecomposeAux, polyDecomposeAux_coe, coe_polyDecomposeAux⟩

/-- Standard grading of the polynomial ring `A[X]` by polynomial degree. -/
noncomputable instance instPolyGradedAlgebra (A : Type*) [CommRing A] :
    GradedAlgebra (polyGrade A) :=
  (isInternal_polyGrade A).gradedAlgebra

/-- The degree-`n` homogeneous component of `f : A[X]` under `polyGrade A` is
`Polynomial.monomial n (f.coeff n)`. -/
@[simp]
theorem coe_decompose_polyGrade {A : Type*} [CommRing A] (f : A[X]) (n : ℕ) :
    (DirectSum.decompose (polyGrade A) f n : A[X]) = Polynomial.monomial n (f.coeff n) := by
  have h : DirectSum.decompose (polyGrade A) f = polyDecomposeAux f :=
    (isInternal_polyGrade A).1 <| by
      rw [coe_polyDecomposeAux]
      exact (DirectSum.decompose (polyGrade A)).symm_apply_apply f
  rw [h, polyDecomposeAux_apply]
  rfl

/-- The Rees algebra of an ideal semifiltration is a graded `A`-subalgebra of `A[X]`. -/
theorem semifiltrationReesAlgebra_isHomogeneous {A : Type*} [CommRing A] (I : ℕ → Ideal A)
    (hI : IsIdealSemifiltration I) :
    SetLike.IsHomogeneous (polyGrade A) (semifiltrationReesAlgebra I hI) := by
  intro i f hf
  rw [coe_decompose_polyGrade, monomial_mem_semifiltrationReesAlgebra_iff]
  exact (mem_semifiltrationReesAlgebra_iff I hI).mp hf i

/-- For a subalgebra `T ≤ A[X]` and `ρ : ℕ`, the ideal of coefficients `a : A` such that
`Polynomial.monomial ρ a ∈ T` (equivalently `a • X ^ ρ ∈ T`). -/
def gradedSubalgebraCoeffIdeal {A : Type*} [CommRing A] (T : Subalgebra A A[X]) (ρ : ℕ) :
    Ideal A where
  carrier := {a : A | Polynomial.monomial ρ a ∈ T}
  add_mem' {a b} ha hb := by
    simpa only [Set.mem_ofPred_eq, map_add] using T.add_mem ha hb
  zero_mem' := by
    simpa only [Set.mem_ofPred_eq, map_zero] using T.zero_mem
  smul_mem' c a ha := by
    change Polynomial.monomial ρ (c • a) ∈ T
    rw [← Polynomial.smul_monomial]
    exact T.smul_mem ha c

@[simp]
theorem mem_gradedSubalgebraCoeffIdeal_iff {A : Type*} [CommRing A] {T : Subalgebra A A[X]}
    {ρ : ℕ} {a : A} :
    a ∈ gradedSubalgebraCoeffIdeal T ρ ↔ Polynomial.monomial ρ a ∈ T :=
  Iff.rfl

/-- Characterization of `gradedSubalgebraCoeffIdeal` in terms of `a • X ^ ρ ∈ T`. -/
theorem mem_gradedSubalgebraCoeffIdeal_iff_smul_X_pow {A : Type*} [CommRing A]
    {T : Subalgebra A A[X]} {ρ : ℕ} {a : A} :
    a ∈ gradedSubalgebraCoeffIdeal T ρ ↔ a • (Polynomial.X : A[X]) ^ ρ ∈ T := by
  rw [mem_gradedSubalgebraCoeffIdeal_iff, ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul']

/-- The coefficient ideals `gradedSubalgebraCoeffIdeal T ρ` of a subalgebra `T ≤ A[X]` form an
ideal semifiltration of `A`. -/
theorem gradedSubalgebraCoeffIdeal_isIdealSemifiltration {A : Type*} [CommRing A]
    (T : Subalgebra A A[X]) :
    IsIdealSemifiltration (gradedSubalgebraCoeffIdeal T) where
  zero_eq_top := by
    ext a
    simp only [mem_gradedSubalgebraCoeffIdeal_iff, Submodule.mem_top, iff_true]
    rw [Polynomial.monomial_zero_left, ← Polynomial.algebraMap_eq]
    exact T.algebraMap_mem a
  mul_le m n := by
    refine Ideal.mul_le.mpr fun a ha b hb => ?_
    rw [mem_gradedSubalgebraCoeffIdeal_iff, ← Polynomial.monomial_mul_monomial]
    exact T.mul_mem ha hb

/-- Mutually inverse bijection between ideal semifiltrations of `A` and graded `A`-subalgebras
of `A[X]`. -/
noncomputable def idealSemifiltrationEquivGradedSubalgebra (A : Type*) [CommRing A] :
    {I : ℕ → Ideal A // IsIdealSemifiltration I} ≃
      {T : Subalgebra A A[X] // SetLike.IsHomogeneous (polyGrade A) T} where
  toFun I := ⟨semifiltrationReesAlgebra I.1 I.2, semifiltrationReesAlgebra_isHomogeneous I.1 I.2⟩
  invFun T := ⟨gradedSubalgebraCoeffIdeal T.1, gradedSubalgebraCoeffIdeal_isIdealSemifiltration T.1⟩
  left_inv I := by
    ext ρ a
    exact monomial_mem_semifiltrationReesAlgebra_iff I.1 I.2
  right_inv T := by
    ext f
    dsimp only
    rw [mem_semifiltrationReesAlgebra_iff]
    constructor
    · intro hf
      rw [f.as_sum_support]
      refine T.1.sum_mem fun n _ => ?_
      exact hf n
    · intro hf n
      have hdec := T.2 n hf
      rwa [coe_decompose_polyGrade] at hdec

@[simp]
theorem idealSemifiltrationEquivGradedSubalgebra_apply (A : Type*) [CommRing A]
    (I : {I : ℕ → Ideal A // IsIdealSemifiltration I}) :
    (idealSemifiltrationEquivGradedSubalgebra A I : Subalgebra A A[X]) =
      semifiltrationReesAlgebra I.1 I.2 :=
  rfl

@[simp]
theorem idealSemifiltrationEquivGradedSubalgebra_symm_apply (A : Type*) [CommRing A]
    (T : {T : Subalgebra A A[X] // SetLike.IsHomogeneous (polyGrade A) T}) :
    ((idealSemifiltrationEquivGradedSubalgebra A).symm T : ℕ → Ideal A) =
      gradedSubalgebraCoeffIdeal T.1 :=
  rfl

end ReesAndGrading

/-! ## Section 2.3: Reduction to ring integrality, degree-1 criterion, sums, and products -/

section ReductionAndArithmetic

/-- An element `u : B` is `n`-integral over `(A, I)` if and only if `C u * X` in `B[X]` is
`n`-integral over the Rees algebra `semifiltrationReesAlgebra I hI`. -/
theorem theorem7 {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    {I : ℕ → Ideal A} (hI : IsIdealSemifiltration I) {n : ℕ} {u : B} :
    IsNIntegralOver A B I n u ↔
      @IsNIntegral (semifiltrationReesAlgebra I hI) B[X] _ _ (reesPolyAlgebra A B I hI) n
        (Polynomial.C u * Polynomial.X) := by
  let := reesPolyAlgebra A B I hI
  constructor
  · rintro ⟨a, hsum, han, ha⟩
    let q : Fin n → semifiltrationReesAlgebra I hI := fun k =>
      ⟨Polynomial.monomial (n - k.val) (a k.val),
        (monomial_mem_semifiltrationReesAlgebra_iff I hI).mpr (ha k.val k.isLt.le)⟩
    let P : (semifiltrationReesAlgebra I hI)[X] :=
      X ^ n + ∑ k : Fin n, C (q k) * X ^ k.val
    refine ⟨P, isMonicOfFormalDegree_iff_exists_coeffs.mpr ⟨q, rfl⟩, ?_⟩
    have hev : aeval (Polynomial.C u * Polynomial.X) P =
        Polynomial.monomial n (∑ k ∈ Finset.range (n + 1), algebraMap A B (a k) * u ^ k) := by
      simp only [P, aeval_def, eval₂_add, eval₂_pow, eval₂_X, eval₂_finsetSum, eval₂_mul, eval₂_C]
      have hterm : ∀ k : Fin n,
          algebraMap (semifiltrationReesAlgebra I hI) B[X] (q k) *
              (Polynomial.C u * Polynomial.X) ^ k.val =
            Polynomial.monomial n (algebraMap A B (a k.val) * u ^ k.val) := by
        intro k
        have h1 : algebraMap (semifiltrationReesAlgebra I hI) B[X] (q k) =
            Polynomial.monomial (n - k.val) (algebraMap A B (a k.val)) := by
          simp [reesPolyAlgebra_algebraMap_apply, q]
        have h2 : (Polynomial.C u * Polynomial.X) ^ k.val =
            Polynomial.monomial k.val (u ^ k.val) := by
          rw [mul_pow, ← map_pow, Polynomial.C_mul_X_pow_eq_monomial]
        rw [h1, h2, Polynomial.monomial_mul_monomial, Nat.sub_add_cancel k.isLt.le]
      have hlead : (Polynomial.C u * Polynomial.X) ^ n =
          Polynomial.monomial n (algebraMap A B (a n) * u ^ n) := by
        rw [han, map_one, one_mul, mul_pow, ← map_pow, Polynomial.C_mul_X_pow_eq_monomial]
      rw [hlead]
      simp_rw [hterm]
      rw [add_comm, ← map_sum, ← map_add,
        Fin.sum_univ_eq_sum_range (fun k => algebraMap A B (a k) * u ^ k) n,
        ← Finset.sum_range_succ]
    rw [hev, hsum, map_zero]
  · rintro ⟨P, hP, hPu⟩
    let p : ℕ → semifiltrationReesAlgebra I hI := fun k => P.coeff k
    let a : ℕ → A := fun k => (p k : A[X]).coeff (n - k)
    refine ⟨a, ?_, ?_, ?_⟩
    · have hPsum := Polynomial.as_sum_range_C_mul_X_pow' P (Nat.lt_succ_of_le hP.1)
      have hev0 : aeval (Polynomial.C u * Polynomial.X)
          (∑ k ∈ Finset.range (n + 1), C (p k) * X ^ k) = 0 := by
        dsimp only [p]
        rw [← Nat.succ_eq_add_one, ← hPsum]
        exact hPu
      have hcoeffn :
          (aeval (Polynomial.C u * Polynomial.X)
            (∑ k ∈ Finset.range (n + 1), C (p k) * X ^ k)).coeff n = 0 := by
        rw [hev0, coeff_zero]
      simp only [aeval_def, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X,
        finsetSum_coeff] at hcoeffn
      rw [← hcoeffn]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hterm :
          algebraMap (semifiltrationReesAlgebra I hI) B[X] (p k) *
              (Polynomial.C u * Polynomial.X) ^ k =
            (algebraMap (semifiltrationReesAlgebra I hI) B[X] (p k) * Polynomial.C (u ^ k)) *
              Polynomial.X ^ k := by
        rw [mul_pow, ← map_pow]
        ring
      rw [hterm, Polynomial.coeff_mul_X_pow', ite_eq_left_iff.mpr fun h => absurd hk' h,
        Polynomial.coeff_mul_C]
      simp [reesPolyAlgebra_algebraMap_apply, a, p]
    · have hpn : p n = 1 := hP.2
      simp [a, hpn]
    · intro i _
      exact (mem_semifiltrationReesAlgebra_iff I hI).mp (p i).2 (n - i)

/-- Every element `u : B` that is `n`-integral over `(A, I)` is `n`-integral over `A`. -/
theorem isNIntegral_of_isNIntegralOver {A : Type u} {B : Type v} [CommRing A] [CommRing B]
    [Algebra A B] {I : ℕ → Ideal A} (hI : IsIdealSemifiltration I) {n : ℕ} {u : B}
    (hu : IsNIntegralOver A B I n u) :
    IsNIntegral A B n u := by
  let := reesPolyAlgebra A B I hI
  obtain ⟨P, hP, hPeval⟩ := (theorem7 hI).mp hu
  let ev : semifiltrationReesAlgebra I hI →+* A :=
    (Polynomial.evalRingHom (1 : A)).comp (semifiltrationReesAlgebra I hI).val.toRingHom
  refine ⟨P.map ev, isMonicOfFormalDegree_map ev hP, ?_⟩
  have hcomm : ∀ p : semifiltrationReesAlgebra I hI,
      (algebraMap (semifiltrationReesAlgebra I hI) B[X] p).eval 1 = algebraMap A B (ev p) := by
    intro p
    simp [ev, reesPolyAlgebra_algebraMap_apply, Polynomial.eval_map]
  have hev1 := congrArg (Polynomial.evalRingHom (1 : B)) hPeval
  rw [aeval_def, eval₂_eq_sum, sum_def, map_sum, map_zero] at hev1
  simp only [map_mul, map_pow, coe_evalRingHom, eval_C, eval_X, mul_one] at hev1
  rw [aeval_def, eval₂_map, eval₂_eq_sum, sum_def]
  refine Eq.trans ?_ hev1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [RingHom.comp_apply, hcomm (P.coeff k)]

/-- For `u : A`, `algebraMap A B u` is `1`-integral over `(A, I)` if and only if
`algebraMap A B u ∈ Submodule.map (Algebra.linearMap A B) (I 1)` (`I_1 · 1_B`). -/
theorem theorem8a {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    {I : ℕ → Ideal A} (hI : IsIdealSemifiltration I) (u : A) :
    IsNIntegralOver A B I 1 (algebraMap A B u) ↔
      algebraMap A B u ∈ Submodule.map (Algebra.linearMap A B) (I 1) := by
  constructor
  · rintro ⟨a, hsum, ha1, ha⟩
    have ha0 : -a 0 ∈ I 1 := (I 1).neg_mem (ha 0 (Nat.zero_le 1))
    rw [Finset.sum_range_succ, Finset.sum_range_one, ha1, map_one, one_mul, pow_zero, mul_one,
      pow_one] at hsum
    refine ⟨-a 0, ha0, ?_⟩
    rw [Algebra.linearMap_apply, map_neg]
    exact (eq_neg_of_add_eq_zero_right hsum).symm
  · rintro ⟨w, hw, hwu⟩
    refine ⟨fun k => if k = 0 then -w else 1, ?_, by simp, ?_⟩
    · rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [↓reduceIte, pow_zero, mul_one, Nat.one_ne_zero, map_one, pow_one, one_mul]
      rw [map_neg, ← Algebra.linearMap_apply, hwu, neg_add_cancel]
    · intro i hi
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
      · simpa using (I 1).neg_mem hw
      · simp [hI.zero_eq_top]

/-- If `x` is `m`-integral over `(A, I)` and `y` is `n`-integral over `(A, I)`, then `x + y` is
`(n * m)`-integral over `(A, I)`. -/
theorem theorem8b {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    {I : ℕ → Ideal A} (hI : IsIdealSemifiltration I) {m n : ℕ} {x y : B}
    (hx : IsNIntegralOver A B I m x) (hy : IsNIntegralOver A B I n y) :
    IsNIntegralOver A B I (n * m) (x + y) := by
  let := reesPolyAlgebra A B I hI
  have hx' := (theorem7 hI).mp hx
  have hy' := (theorem7 hI).mp hy
  have hsum := theorem5b hx' hy'
  have heq : Polynomial.C x * Polynomial.X + Polynomial.C y * Polynomial.X =
      Polynomial.C (x + y) * Polynomial.X := by
    rw [← add_mul, map_add]
  rw [heq] at hsum
  exact (theorem7 hI).mpr hsum

/-- Base change of `n`-integrality: if `A'` is an `A`-algebra and `B'` is a compatible
`A'`-algebra, then every `v : B'` that is `n`-integral over `A` is `n`-integral over `A'`. -/
theorem lem_I {A : Type u} (A' : Type v) {B' : Type w} [CommRing A] [CommRing A'] [CommRing B']
    [Algebra A A'] [Algebra A' B'] [Algebra A B'] [IsScalarTower A A' B'] {n : ℕ} {v : B'}
    (hv : IsNIntegral A B' n v) :
    IsNIntegral A' B' n v := by
  obtain ⟨P, hP, hPv⟩ := hv
  refine ⟨P.map (algebraMap A A'), isMonicOfFormalDegree_map (algebraMap A A') hP, ?_⟩
  have hcomp : (algebraMap A' B').comp (algebraMap A A') = algebraMap A B' := by
    ext x
    exact (IsScalarTower.algebraMap_apply A A' B' x).symm
  rw [← Polynomial.aeval_eq_aeval_map hcomp P v]
  exact hPv

private theorem isNIntegral_C {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    {n : ℕ} {y : B} (hy : IsNIntegral A B n y) :
    IsNIntegral A B[X] n (Polynomial.C y) := by
  obtain ⟨P, hP, hPy⟩ := hy
  refine ⟨P, hP, ?_⟩
  change aeval (Polynomial.CAlgHom (R := A) y) P = 0
  rw [Polynomial.aeval_algHom_apply, hPy, map_zero]

/-- If `x` is `m`-integral over `(A, I)` and `y` is `n`-integral over `A`, then `x * y` is
`(n * m)`-integral over `(A, I)`. -/
theorem theorem8c {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    {I : ℕ → Ideal A} (hI : IsIdealSemifiltration I) {m n : ℕ} {x y : B}
    (hx : IsNIntegralOver A B I m x) (hy : IsNIntegral A B n y) :
    IsNIntegralOver A B I (n * m) (x * y) := by
  let := reesPolyAlgebra A B I hI
  have := reesPolyAlgebra_isScalarTower A B I hI
  have hx' := (theorem7 hI).mp hx
  have hy' : IsNIntegral (semifiltrationReesAlgebra I hI) B[X] n (Polynomial.C y) :=
    lem_I (semifiltrationReesAlgebra I hI) (isNIntegral_C hy)
  have hprod := theorem5c hx' hy'
  have heq : (Polynomial.C x * Polynomial.X) * Polynomial.C y =
      Polynomial.C (x * y) * Polynomial.X := by
    rw [map_mul]
    ring
  rw [heq] at hprod
  exact (theorem7 hI).mpr hprod

end ReductionAndArithmetic

/-! ## Section 2.4: Base change and transitivity -/

section Transitivity

/-- Pushing an ideal semifiltration `(I ρ)` of `A` forward along `algebraMap A A'` produces an
ideal semifiltration of `A'`. -/
theorem lem_J {A : Type u} (A' : Type v) [CommRing A] [CommRing A'] [Algebra A A']
    (I : ℕ → Ideal A) (hI : IsIdealSemifiltration I) :
    IsIdealSemifiltration (fun ρ ↦ (I ρ).map (algebraMap A A')) where
  zero_eq_top := by rw [hI.zero_eq_top, Ideal.map_top]
  mul_le a b := by
    rw [← Ideal.map_mul]
    exact Ideal.map_mono (hI.mul_le a b)

/-- For an `A`-algebra `A'`, a compatible `A'`-algebra `B'`, and `v : B'`, the `A`-submodule
product `A' · A[v]` equals `A'[v]` inside `B'`. -/
theorem lem_K (A : Type u) (A' : Type v) {B' : Type w} [CommRing A] [CommRing A'] [CommRing B']
    [Algebra A A'] [Algebra A' B'] [Algebra A B'] [IsScalarTower A A' B'] (v : B') :
    (Submodule.map (Algebra.linearMap A' B') ⊤).restrictScalars A *
        (Algebra.adjoin A {v}).toSubmodule =
      (Algebra.adjoin A' {v}).toSubmodule.restrictScalars A := by
  apply le_antisymm
  · refine Submodule.mul_le.mpr fun x hx y hy => ?_
    change x * y ∈ Algebra.adjoin A' {v}
    obtain ⟨a', -, rfl⟩ := hx
    have ha' : Algebra.linearMap A' B' a' ∈ Algebra.adjoin A' {v} :=
      (Algebra.adjoin A' {v}).algebraMap_mem a'
    have hy' : y ∈ Algebra.adjoin A' {v} := by
      have hle : Algebra.adjoin A {v} ≤ (Algebra.adjoin A' {v}).restrictScalars A := by
        refine Algebra.adjoin_le ?_
        rintro _ rfl
        exact Algebra.subset_adjoin rfl
      exact hle hy
    exact (Algebra.adjoin A' {v}).mul_mem ha' hy'
  · intro x hx
    change x ∈ Algebra.adjoin A' {v} at hx
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
    obtain ⟨P, rfl⟩ := hx
    change aeval v P ∈ _
    rw [aeval_def, Polynomial.as_sum_support_C_mul_X_pow P, eval₂_finsetSum]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X]
    refine Submodule.mul_mem_mul ?_ ?_
    · exact ⟨P.coeff k, Submodule.mem_top, rfl⟩
    · exact (Algebra.adjoin A {v}).pow_mem (Algebra.subset_adjoin rfl) k

/-- Pushing an ideal semifiltration `(I ρ)` of `A` forward to `A[v]` gives an ideal
semifiltration `(I ρ · A[v])` of `A[v]`. -/
theorem theorem9a {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    (I : ℕ → Ideal A) (hI : IsIdealSemifiltration I) (v : B) :
    IsIdealSemifiltration
      (fun ρ ↦ (I ρ).map (algebraMap A (Algebra.adjoin A {v}))) :=
  lem_J (Algebra.adjoin A {v}) I hI

private theorem adjoin_C_eq_range_CAlgHom {A : Type u} {B : Type v} [CommRing A] [CommRing B]
    [Algebra A B] (v : B) :
    (Algebra.adjoin A
        {(Polynomial.C (⟨v, Algebra.subset_adjoin rfl⟩ : Algebra.adjoin A {v}) :
          (Algebra.adjoin A {v})[X])}).toSubmodule =
      Submodule.map (Polynomial.CAlgHom (R := A) (A := Algebra.adjoin A {v})).toLinearMap ⊤ := by
  let vS : Algebra.adjoin A {v} := ⟨v, Algebra.subset_adjoin rfl⟩
  have hS : Algebra.adjoin A {vS} = ⊤ := by
    refine Subalgebra.map_injective (f := (Algebra.adjoin A {v}).val) Subtype.val_injective ?_
    rw [AlgHom.map_adjoin, Algebra.map_top, Subalgebra.range_val]
    simp [vS]
  have hmap : Algebra.adjoin A {(Polynomial.C vS : (Algebra.adjoin A {v})[X])} =
      (Algebra.adjoin A {vS}).map (Polynomial.CAlgHom (R := A) (A := Algebra.adjoin A {v})) := by
    rw [AlgHom.map_adjoin]
    simp [Polynomial.CAlgHom_apply]
  rw [hmap, hS, Algebra.map_top]
  ext f
  simp [AlgHom.mem_range]

/-- Inside `(A[v])[Y]`, the Rees algebra of `(I_ρ A[v])` equals the `A[(I_ρ) * Y]`-subalgebra
generated by `v`. -/
theorem semifiltrationReesAlgebra_adjoin_eq_adjoin {A : Type u} {B : Type v} [CommRing A]
    [CommRing B] [Algebra A B] (I : ℕ → Ideal A) (hI : IsIdealSemifiltration I) (v : B) :
    let := reesPolyAlgebra A (Algebra.adjoin A {v}) I hI
    have := reesPolyAlgebra_isScalarTower A (Algebra.adjoin A {v}) I hI
    (semifiltrationReesAlgebra
        (fun ρ ↦ (I ρ).map (algebraMap A (Algebra.adjoin A {v})))
        (theorem9a I hI v)).restrictScalars A =
      (Algebra.adjoin (semifiltrationReesAlgebra I hI)
        {(Polynomial.C (⟨v, Algebra.subset_adjoin rfl⟩ : Algebra.adjoin A {v}) :
          (Algebra.adjoin A {v})[X])}).restrictScalars A := by
  let S := Algebra.adjoin A {v}
  let vS : S := ⟨v, Algebra.subset_adjoin rfl⟩
  let R := semifiltrationReesAlgebra I hI
  let I_S := fun ρ ↦ (I ρ).map (algebraMap A S)
  let hI_S := theorem9a I hI v
  let R_S := semifiltrationReesAlgebra I_S hI_S
  let := reesPolyAlgebra A S I hI
  have := reesPolyAlgebra_isScalarTower A S I hI
  have hK := lem_K A R (B' := S[X]) (Polynomial.C vS : S[X])
  have hsub : R_S.toSubmodule.restrictScalars A =
      (Submodule.map (Algebra.linearMap R S[X]) ⊤).restrictScalars A *
        (Algebra.adjoin A {(Polynomial.C vS : S[X])}).toSubmodule := by
    apply le_antisymm
    · intro f hf
      change f ∈ R_S at hf
      rw [← Subalgebra.mem_toSubmodule, semifiltrationReesAlgebra_toSubmodule_eq_iSup] at hf
      have hle : (⨆ i : ℕ, Submodule.map ((Polynomial.monomial i).restrictScalars S)
            (I_S i : Submodule S S)).restrictScalars A ≤
          (Submodule.map (Algebra.linearMap R S[X]) ⊤).restrictScalars A *
            (Algebra.adjoin A {(Polynomial.C vS : S[X])}).toSubmodule := by
        intro g hg
        change g ∈ ⨆ i : ℕ, Submodule.map ((Polynomial.monomial i).restrictScalars S)
            (I_S i : Submodule S S) at hg
        induction hg using Submodule.iSup_induction' with
        | mem i x hx =>
          rcases hx with ⟨s, hs, rfl⟩
          change s ∈ Ideal.span ((algebraMap A S) '' (I i : Set A)) at hs
          induction hs using Submodule.span_induction with
          | mem _ hmem =>
            rcases hmem with ⟨a, ha, rfl⟩
            change Polynomial.monomial i (algebraMap A S a) ∈ _
            have hmon : (Polynomial.monomial i (algebraMap A S a) : S[X]) =
                algebraMap R S[X] ⟨Polynomial.monomial i a,
                  (monomial_mem_semifiltrationReesAlgebra_iff I hI).mpr ha⟩ *
                  (1 : S[X]) := by
              rw [mul_one]
              dsimp only [R, S]
              rw [reesPolyAlgebra_algebraMap_apply, Polynomial.map_monomial]
            rw [hmon]
            refine Submodule.mul_mem_mul ?_ ?_
            · exact ⟨_, Submodule.mem_top, rfl⟩
            · exact (Algebra.adjoin A {(Polynomial.C vS : S[X])}).one_mem
          | zero =>
            simp only [map_zero]
            exact Submodule.zero_mem _
          | add x y _ _ hx' hy' =>
            simp only [map_add]
            exact Submodule.add_mem _ hx' hy'
          | smul c x _ hx' =>
            change Polynomial.monomial i (c * x) ∈ _
            have hmul : (Polynomial.monomial i (c * x) : S[X]) =
                Polynomial.monomial i x * Polynomial.C c := by
              rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
                map_mul]
              ring
            rw [hmul]
            have hCc : Polynomial.C c ∈ Algebra.adjoin A {(Polynomial.C vS : S[X])} := by
              rw [← Subalgebra.mem_toSubmodule, adjoin_C_eq_range_CAlgHom v]
              exact ⟨c, Submodule.mem_top, rfl⟩
            refine Submodule.mul_induction_on hx' ?_ ?_
            · intro l hl r hr
              rw [mul_assoc]
              exact Submodule.mul_mem_mul hl ((Algebra.adjoin A {(Polynomial.C vS : S[X])}).mul_mem
                hr hCc)
            · intro u₁ u₂ hu₁ hu₂
              rw [add_mul]
              exact Submodule.add_mem _ hu₁ hu₂
        | zero => exact Submodule.zero_mem _
        | add x y _ _ hx' hy' => exact Submodule.add_mem _ hx' hy'
      exact hle hf
    · refine Submodule.mul_le.mpr fun l hl r hr => ?_
      change l * r ∈ R_S
      obtain ⟨p, -, rfl⟩ := hl
      have hp_mem : algebraMap R S[X] p ∈ R_S := by
        rw [mem_semifiltrationReesAlgebra_iff]
        intro n
        change ((p : A[X]).map (algebraMap A S)).coeff n ∈ I_S n
        rw [coeff_map]
        exact Ideal.mem_map_of_mem _ ((mem_semifiltrationReesAlgebra_iff I hI).mp p.2 n)
      have hr_mem : r ∈ R_S := by
        have hle : Algebra.adjoin A {(Polynomial.C vS : S[X])} ≤ R_S.restrictScalars A := by
          refine Algebra.adjoin_le ?_
          rintro _ rfl
          change Polynomial.C vS ∈ R_S
          rw [mem_semifiltrationReesAlgebra_iff]
          intro n
          rw [coeff_C]
          split_ifs with hn
          · subst hn
            dsimp only [I_S, S]
            rw [hI_S.zero_eq_top]
            exact Submodule.mem_top
          · exact (I_S n).zero_mem
        exact hle hr
      exact R_S.mul_mem hp_mem hr_mem
  have hsub' : R_S.toSubmodule.restrictScalars A =
      (Algebra.adjoin R {(Polynomial.C vS : S[X])}).toSubmodule.restrictScalars A :=
    hsub.trans hK
  ext f
  exact SetLike.ext_iff.mp hsub' f

/-- Pushing `semifiltrationReesAlgebra` of `(I_ρ A[v])` from `(A[v])[Y]` into `B[Y]` yields
the `A[(I_ρ) * Y]`-subalgebra generated by `v` inside `B[Y]`. -/
theorem map_semifiltrationReesAlgebra_adjoin_eq_adjoin {A : Type u} {B : Type v} [CommRing A]
    [CommRing B] [Algebra A B] (I : ℕ → Ideal A) (hI : IsIdealSemifiltration I) (v : B) :
    let := reesPolyAlgebra A B I hI
    have := reesPolyAlgebra_isScalarTower A B I hI
    ((semifiltrationReesAlgebra
        (fun ρ ↦ (I ρ).map (algebraMap A (Algebra.adjoin A {v})))
        (theorem9a I hI v)).restrictScalars A).map
        (Polynomial.mapAlgHom (Algebra.adjoin A {v}).val) =
      (Algebra.adjoin (semifiltrationReesAlgebra I hI)
        {(Polynomial.C v : B[X])}).restrictScalars A := by
  let S := Algebra.adjoin A {v}
  let vS : S := ⟨v, Algebra.subset_adjoin rfl⟩
  let R := semifiltrationReesAlgebra I hI
  let := reesPolyAlgebra A S I hI
  have := reesPolyAlgebra_isScalarTower A S I hI
  let := reesPolyAlgebra A B I hI
  have := reesPolyAlgebra_isScalarTower A B I hI
  have heq := semifiltrationReesAlgebra_adjoin_eq_adjoin I hI v
  have heq_map := congrArg (Subalgebra.map (Polynomial.mapAlgHom S.val)) heq
  rw [heq_map]
  ext f
  simp only [Subalgebra.mem_map, Subalgebra.mem_restrictScalars,
    Polynomial.coe_mapAlgHom]
  constructor
  · rintro ⟨g, hg, rfl⟩
    let φ : S[X] →ₐ[R] B[X] :=
      { toRingHom := Polynomial.mapRingHom S.val
        commutes' := fun p => by
          change ((p : A[X]).map (algebraMap A S)).map S.val = (p : A[X]).map (algebraMap A B)
          rw [Polynomial.map_map]
          rfl }
    have hmem : φ g ∈ Algebra.adjoin R {(Polynomial.C v : B[X])} := by
      have hφ : Algebra.adjoin R {(Polynomial.C v : B[X])} =
          (Algebra.adjoin R {(Polynomial.C vS : S[X])}).map φ := by
        rw [AlgHom.map_adjoin]
        congr 1
        ext q
        simp [φ, vS]
      rw [hφ]
      exact ⟨g, hg, rfl⟩
    exact hmem
  · intro hf
    let φ : S[X] →ₐ[R] B[X] :=
      { toRingHom := Polynomial.mapRingHom S.val
        commutes' := fun p => by
          change ((p : A[X]).map (algebraMap A S)).map S.val = (p : A[X]).map (algebraMap A B)
          rw [Polynomial.map_map]
          rfl }
    have hφ : Algebra.adjoin R {(Polynomial.C v : B[X])} =
        (Algebra.adjoin R {(Polynomial.C vS : S[X])}).map φ := by
      rw [AlgHom.map_adjoin]
      congr 1
      ext q
      simp [φ, vS]
    rw [hφ] at hf
    obtain ⟨g, hg, rfl⟩ := hf
    exact ⟨g, hg, rfl⟩

/-- Transitivity of `n`-integrality over ideal semifiltrations: if `v : B` is `m`-integral over
`A` and `u : B` is `n`-integral over `(A[v], (I_ρ A[v]))`, then `u` is `(n * m)`-integral over
`(A, I)`. -/
theorem theorem9b {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    {I : ℕ → Ideal A} (hI : IsIdealSemifiltration I) {v u : B} {m n : ℕ}
    (hv : IsNIntegral A B m v)
    (hu : IsNIntegralOver (Algebra.adjoin A {v}) B
      (fun ρ ↦ (I ρ).map (algebraMap A (Algebra.adjoin A {v}))) n u) :
    IsNIntegralOver A B I (n * m) u := by
  let S := Algebra.adjoin A {v}
  let I_S := fun ρ ↦ (I ρ).map (algebraMap A S)
  let hI_S := theorem9a I hI v
  let R := semifiltrationReesAlgebra I hI
  let R_S := semifiltrationReesAlgebra I_S hI_S
  have hu' : @IsNIntegral R_S B[X] _ _ (reesPolyAlgebra S B I_S hI_S) n
      (Polynomial.C u * Polynomial.X) :=
    (theorem7 hI_S).mp hu
  let := reesPolyAlgebra A B I hI
  have := reesPolyAlgebra_isScalarTower A B I hI
  have hv' : IsNIntegral R B[X] m (Polynomial.C v) :=
    lem_I R (isNIntegral_C hv)
  have hmap := map_semifiltrationReesAlgebra_adjoin_eq_adjoin I hI v
  let T := Algebra.adjoin R {(Polynomial.C v : B[X])}
  have hu_T : IsNIntegral T B[X] n (Polynomial.C u * Polynomial.X) := by
    let f : R_S →+* B[X] :=
      (Polynomial.mapRingHom S.val).comp R_S.val.toRingHom
    have hf_mem : ∀ p : R_S, f p ∈ T := by
      intro p
      have hp_in : f p ∈ (R_S.restrictScalars A).map (Polynomial.mapAlgHom S.val) :=
        ⟨(p : S[X]), p.2, rfl⟩
      rw [hmap] at hp_in
      exact hp_in
    let g : R_S →+* T := f.codRestrict T hf_mem
    have hcomp :
        (algebraMap T B[X]).comp g = (reesPolyAlgebra S B I_S hI_S).algebraMap :=
      RingHom.ext fun _ => rfl
    exact @isNIntegral_of_ringHom_comp R_S T B[X] _ _ _ (reesPolyAlgebra S B I_S hI_S) _
      g hcomp n (Polynomial.C u * Polynomial.X) hu'
  have htrans := theorem4 hv' hu_T
  exact (theorem7 hI).mpr htrans

end Transitivity

/-! ## Non-vacuity benchmarks -/

section Benchmarks

/-- Concrete non-vacuity benchmark: over `(ℤ, (2ℤ)^ρ)`, the element `2 * √2 : ℤ√2` is
`2`-integral via `theorem8a` and `theorem8c`. -/
theorem isNIntegralOver_two_mul_sqrtd_two :
    IsNIntegralOver ℤ (ℤ√2) (fun ρ ↦ (Ideal.span {(2 : ℤ)}) ^ ρ) 2 (2 * Zsqrtd.sqrtd) := by
  have hI : IsIdealSemifiltration (fun ρ ↦ (Ideal.span {(2 : ℤ)}) ^ ρ) :=
    isIdealSemifiltration_pow (Ideal.span {(2 : ℤ)})
  have h2 : IsNIntegralOver ℤ (ℤ√2) (fun ρ ↦ (Ideal.span {(2 : ℤ)}) ^ ρ) 1
      (algebraMap ℤ (ℤ√2) 2) := by
    rw [theorem8a hI]
    refine ⟨2, ?_, rfl⟩
    rw [pow_one]
    exact Ideal.subset_span rfl
  have hprod := theorem8c hI h2 isNIntegral_sqrtd_two
  simpa using hprod

/-- Concrete non-vacuity benchmark: `2 * √2 + 2 * √2` is `4`-integral over `(ℤ, (2ℤ)^ρ)` via
`theorem8b`. -/
theorem isNIntegralOver_four_mul_sqrtd_two :
    IsNIntegralOver ℤ (ℤ√2) (fun ρ ↦ (Ideal.span {(2 : ℤ)}) ^ ρ) 4
      (2 * Zsqrtd.sqrtd + 2 * Zsqrtd.sqrtd) := by
  have hI : IsIdealSemifiltration (fun ρ ↦ (Ideal.span {(2 : ℤ)}) ^ ρ) :=
    isIdealSemifiltration_pow (Ideal.span {(2 : ℤ)})
  exact theorem8b hI isNIntegralOver_two_mul_sqrtd_two isNIntegralOver_two_mul_sqrtd_two

/-- Concrete non-vacuity benchmark: in `ZMod 4`, the nilpotent element `2` is `2`-integral over
`(ZMod 4, ⊥^ρ)` and not `1`-integral over `(ZMod 4, ⊥^ρ)`. -/
theorem zmod_four_nilpotent_benchmark :
    IsNIntegralOver (ZMod 4) (ZMod 4) (fun ρ ↦ (⊥ : Ideal (ZMod 4)) ^ ρ) 2 2 ∧
      ¬ IsNIntegralOver (ZMod 4) (ZMod 4) (fun ρ ↦ (⊥ : Ideal (ZMod 4)) ^ ρ) 1 2 := by
  simp only [isNIntegralOver_bot_pow_iff]
  decide

/-- Concrete non-vacuity and sharpness benchmark for the degree-`1` criterion: over
`(ℤ, (⊤, 2ℤ, 2ℤ, ...))`, `algebraMap ℤ (ℤ√2) 2` is `1`-integral whereas `1` is not. -/
theorem const_succ_degree_one_benchmark :
    IsNIntegralOver ℤ (ℤ√2) (fun ρ ↦ if ρ = 0 then ⊤ else Ideal.span {(2 : ℤ)}) 1
        (algebraMap ℤ (ℤ√2) 2) ∧
      ¬ IsNIntegralOver ℤ (ℤ√2) (fun ρ ↦ if ρ = 0 then ⊤ else Ideal.span {(2 : ℤ)}) 1
        (algebraMap ℤ (ℤ√2) 1) := by
  have hI : IsIdealSemifiltration (fun ρ ↦ if ρ = 0 then ⊤ else Ideal.span {(2 : ℤ)}) :=
    isIdealSemifiltration_const_succ (Ideal.span {(2 : ℤ)})
  refine ⟨?_, ?_⟩
  · rw [theorem8a hI]
    exact ⟨2, Ideal.subset_span rfl, rfl⟩
  · rw [theorem8a hI]
    rintro ⟨w, hw, hweq⟩
    have hre : w = 1 := by
      have := congrArg Zsqrtd.re hweq
      simpa using this
    subst hre
    change (1 : ℤ) ∈ if (1 : ℕ) = 0 then ⊤ else Ideal.span {(2 : ℤ)} at hw
    simp only [Nat.one_ne_zero, ↓reduceIte, Ideal.mem_span_singleton] at hw
    omega

/-- Concrete non-vacuity benchmark for transitivity over ideal semifiltrations: `2 * (1 + √2)`
in `ℤ√2` is `2`-integral over `(ℤ, (2ℤ)^ρ)` via `theorem9a` and `theorem9b`. -/
theorem theorem9b_sqrtd_benchmark :
    IsNIntegralOver ℤ (ℤ√2) (fun ρ ↦ (Ideal.span {(2 : ℤ)}) ^ ρ) 2
      (2 * (1 + Zsqrtd.sqrtd)) := by
  let I : ℕ → Ideal ℤ := fun ρ ↦ (Ideal.span {(2 : ℤ)}) ^ ρ
  have hI : IsIdealSemifiltration I := isIdealSemifiltration_pow (Ideal.span {(2 : ℤ)})
  let S := Algebra.adjoin ℤ {(Zsqrtd.sqrtd : ℤ√2)}
  let vS : S := ⟨(Zsqrtd.sqrtd : ℤ√2), Algebra.subset_adjoin rfl⟩
  let uS : S := algebraMap ℤ S 2 * (1 + vS)
  have huS_mem : uS ∈ (I 1).map (algebraMap ℤ S) := by
    have h2 : (2 : ℤ) ∈ I 1 := by
      dsimp only [I]
      rw [pow_one]
      exact Ideal.subset_span rfl
    exact Ideal.mul_mem_right (1 + vS) _ (Ideal.mem_map_of_mem _ h2)
  have huS_int : IsNIntegralOver S (ℤ√2) (fun ρ ↦ (I ρ).map (algebraMap ℤ S)) 1
      (algebraMap S (ℤ√2) uS) := by
    rw [theorem8a (theorem9a I hI (Zsqrtd.sqrtd : ℤ√2))]
    exact ⟨uS, huS_mem, rfl⟩
  have hval : algebraMap S (ℤ√2) uS = 2 * (1 + Zsqrtd.sqrtd) := by
    simp [uS, vS, S]
    norm_cast
  rw [hval] at huS_int
  simpa using theorem9b hI isNIntegral_sqrtd_two huS_int

end Benchmarks

end Papers.arxiv_1907_06125

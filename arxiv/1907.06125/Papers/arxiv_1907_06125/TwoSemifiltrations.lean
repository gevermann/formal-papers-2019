module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, "Integrality over ideal
   semifiltrations", arXiv:1907.06125v1 (2019-07-13), https://arxiv.org/abs/1907.06125v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied.
   See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Operations
public import Papers.arxiv_1907_06125.RingIntegrality
public import Papers.arxiv_1907_06125.Semifiltration

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two ideal semifiltrations and acceleration (§3–§4)

This file formalizes Sections 3 and 4 (`integrality-merged.tex`, lines 3012–4575) of Darij
Grinberg's paper *"Integrality over ideal semifiltrations"* (`arXiv:1907.06125v1`, 2019-07-13),
under standard Lean axioms.

## Main declarations

- `theorem10a`, `theorem10b`: the constant full-ring semifiltration `(A)_{ρ}` and the pointwise
  product `(I_ρ * J_ρ)_{ρ}` of two ideal semifiltrations are ideal semifiltrations (Theorem 3.1).
- `theorem11a`, `theorem11b`: half-reduction of `n`-integrality over `(A, (I_ρ * J_ρ)_{ρ})` to
  `n`-integrality of `u * X` over `(A[(I_ρ) * X], (J_τ * A[(I_ρ) * X])_{τ})` (Theorem 3.2).
- `theorem12`: equivalence of `n`-integrality over the trivial semifiltration `(A)_{ρ}` with
  classical `n`-integrality over `A` (Theorem 3.3).
- `lem_I'`, `theorem13`: base change of `n`-integrality over an ideal semifiltration (Lemma 3.5)
  and multiplicativity of `n`-integrality for products `x * y` over `(A, (I_ρ * J_ρ)_{ρ})`
  (Theorem 3.4).
- `theorem14`: `λ`-acceleration `(I_{λ * ρ})_{ρ}` of an ideal semifiltration for any `λ : ℕ`
  (Theorem 4.1).
- `theorem15a`, `theorem15b`, `theorem16`: half-reduction and full Rees-algebra reduction for
  `λ`-accelerated semifiltrations `(I_{λ * ρ} * J_ρ)_{ρ}` and `(I_{λ * ρ})_{ρ}`
  (Theorems 4.2–4.3).
- `theorem17`: accelerated integrality of truncated polynomial shifts over ideal semifiltrations
  (Theorem 4.4).

## Source correspondence

Formalized from `integrality-merged.tex` (`arXiv:1907.06125v1`), lines 3012–4575:
- §3.1 (Theorem 3.1): `theorem10a`, `theorem10b`.
- §3.2 (Theorems 3.2–3.3): `theorem11a`, `theorem11b`, `theorem12`.
- §3.3 (Theorem 3.4, Lemma 3.5): `theorem13`, `lem_I'`.
- §4.1 (Theorem 4.1): `theorem14`.
- §4.2 (Theorems 4.2–4.4): `theorem15a`, `theorem15b`, `theorem16`, `theorem17`.

## Formalization notes

See `README.md` (`## Formalization Notes`). No discrepancies were found in Sections 3–4.
-/

@[expose] public section

namespace Papers.arxiv_1907_06125

open Polynomial

universe u v w

/-! ## Private helpers for Rees-algebra coefficient extraction and base lifting -/

section Helpers

private theorem isNIntegralOver_C {A : Type u} {B : Type v} [CommRing A] [CommRing B]
    [Algebra A B] {I : ℕ → Ideal A} {n : ℕ} {y : B} (hy : IsNIntegralOver A B I n y) :
    IsNIntegralOver A B[X] I n (Polynomial.C y) := by
  rw [isNIntegralOver_iff] at hy ⊢
  obtain ⟨a, hsum, han, ha⟩ := hy
  refine ⟨a, ?_, han, ha⟩
  calc
    ∑ k ∈ Finset.range (n + 1), algebraMap A B[X] (a k) * (Polynomial.C y) ^ k
        = ∑ k ∈ Finset.range (n + 1), Polynomial.C (algebraMap A B (a k) * y ^ k) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Polynomial.algebraMap_apply, ← map_pow, ← map_mul]
    _ = Polynomial.C (∑ k ∈ Finset.range (n + 1), algebraMap A B (a k) * y ^ k) :=
          (map_sum Polynomial.C _ _).symm
    _ = 0 := by rw [hsum, map_zero]

private theorem monomial_mem_map_of_mem_mul {A : Type u} [CommRing A] {I : ℕ → Ideal A}
    (hI : IsIdealSemifiltration I) {K : Ideal A} {m : ℕ} {a : A} (ha : a ∈ I m * K) :
    ∃ haI : a ∈ I m,
      (⟨Polynomial.monomial m a, (monomial_mem_semifiltrationReesAlgebra_iff I hI).mpr haI⟩ :
        semifiltrationReesAlgebra I hI) ∈
          K.map (algebraMap A (semifiltrationReesAlgebra I hI)) := by
  refine Submodule.mul_induction_on ha ?_ ?_
  · intro x hx y hy
    have hxy : x * y ∈ I m := (I m).mul_mem_right y hx
    refine ⟨hxy, ?_⟩
    let q : semifiltrationReesAlgebra I hI :=
      ⟨Polynomial.monomial m x, (monomial_mem_semifiltrationReesAlgebra_iff I hI).mpr hx⟩
    have heq :
        (⟨Polynomial.monomial m (x * y),
          (monomial_mem_semifiltrationReesAlgebra_iff I hI).mpr hxy⟩ :
            semifiltrationReesAlgebra I hI) =
          q * algebraMap A (semifiltrationReesAlgebra I hI) y := by
      ext1
      change Polynomial.monomial m (x * y) = Polynomial.monomial m x * Polynomial.C y
      rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, map_mul]
      ring
    rw [heq]
    exact Ideal.mul_mem_left _ q (Ideal.mem_map_of_mem _ hy)
  · intro u₁ u₂ hu₁ hu₂
    obtain ⟨hu₁I, hu₁mem⟩ := hu₁
    obtain ⟨hu₂I, hu₂mem⟩ := hu₂
    refine ⟨(I m).add_mem hu₁I hu₂I, ?_⟩
    have heq :
        (⟨Polynomial.monomial m (u₁ + u₂),
          (monomial_mem_semifiltrationReesAlgebra_iff I hI).mpr ((I m).add_mem hu₁I hu₂I)⟩ :
            semifiltrationReesAlgebra I hI) =
          ⟨Polynomial.monomial m u₁,
            (monomial_mem_semifiltrationReesAlgebra_iff I hI).mpr hu₁I⟩ +
            ⟨Polynomial.monomial m u₂,
              (monomial_mem_semifiltrationReesAlgebra_iff I hI).mpr hu₂I⟩ := by
      ext1
      simp [map_add]
    rw [heq]
    exact Ideal.add_mem _ hu₁mem hu₂mem

private theorem coeff_mem_mul_of_mem_map_reesAlgebra {A : Type u} [CommRing A]
    {I : ℕ → Ideal A} (hI : IsIdealSemifiltration I) {K : Ideal A}
    {p : semifiltrationReesAlgebra I hI}
    (hp : p ∈ K.map (algebraMap A (semifiltrationReesAlgebra I hI))) :
    ∀ i : ℕ, (p : A[X]).coeff i ∈ I i * K := by
  change p ∈ Ideal.span ((algebraMap A (semifiltrationReesAlgebra I hI)) '' (K : Set A)) at hp
  induction hp using Submodule.span_induction with
  | mem _ hmem =>
    rcases hmem with ⟨j, hj, rfl⟩
    intro i
    change (Polynomial.C j).coeff i ∈ I i * K
    rw [Polynomial.coeff_C]
    split_ifs with hi
    · subst hi
      have h1 : (1 : A) ∈ I 0 := by
        rw [hI.zero_eq_top]
        exact Submodule.mem_top
      simpa using Ideal.mul_mem_mul h1 hj
    · exact (I i * K).zero_mem
  | zero =>
    intro i
    simp [(I i * K).zero_mem]
  | add x y _ _ hx hy =>
    intro i
    simp only [Subalgebra.coe_add, Polynomial.coeff_add]
    exact (I i * K).add_mem (hx i) (hy i)
  | smul q x _ hx =>
    intro i
    change ((q : A[X]) * (x : A[X])).coeff i ∈ I i * K
    rw [Polynomial.coeff_mul]
    refine Submodule.sum_mem _ fun ab hab => ?_
    have hq : (q : A[X]).coeff ab.1 ∈ I ab.1 :=
      (mem_semifiltrationReesAlgebra_iff I hI).mp q.2 ab.1
    have hmul : (q : A[X]).coeff ab.1 * (x : A[X]).coeff ab.2 ∈ I ab.1 * (I ab.2 * K) :=
      Ideal.mul_mem_mul hq (hx ab.2)
    rw [← mul_assoc] at hmul
    have hle : I ab.1 * I ab.2 * K ≤ I i * K := by
      have hab' : ab.1 + ab.2 = i := Finset.mem_antidiagonal.mp hab
      rw [← hab']
      exact Ideal.mul_mono_left (hI.mul_le ab.1 ab.2)
    exact hle hmul

private theorem isNIntegralOver_mul_accel_iff {A : Type u} {B : Type v} [CommRing A]
    [CommRing B] [Algebra A B] {I : ℕ → Ideal A} (hI : IsIdealSemifiltration I)
    {J : ℕ → Ideal A} {l n : ℕ} {u : B} :
    IsNIntegralOver A B (fun ρ ↦ I (l * ρ) * J ρ) n u ↔
      @IsNIntegralOver (semifiltrationReesAlgebra I hI) B[X] _ _ (reesPolyAlgebra A B I hI)
        (fun τ ↦ (J τ).map (algebraMap A (semifiltrationReesAlgebra I hI))) n
        (Polynomial.C u * Polynomial.X ^ l) := by
  let R := semifiltrationReesAlgebra I hI
  let := reesPolyAlgebra A B I hI
  constructor
  · intro hu
    rw [isNIntegralOver_iff] at hu ⊢
    obtain ⟨a, hsum, han, ha⟩ := hu
    have hmem : ∀ k : ℕ, k ≤ n →
        ∃ haI : a k ∈ I (l * (n - k)),
          (⟨Polynomial.monomial (l * (n - k)) (a k),
            (monomial_mem_semifiltrationReesAlgebra_iff I hI).mpr haI⟩ : R) ∈
              (J (n - k)).map (algebraMap A R) :=
      fun k hk => monomial_mem_map_of_mem_mul hI (ha k hk)
    let b : ℕ → R := fun k =>
      if hk : k ≤ n then
        ⟨Polynomial.monomial (l * (n - k)) (a k),
          (monomial_mem_semifiltrationReesAlgebra_iff I hI).mpr (hmem k hk).1⟩
      else 0
    refine ⟨b, ?_, ?_, ?_⟩
    · have hev :
          ∑ k ∈ Finset.range (n + 1),
              algebraMap R B[X] (b k) * (Polynomial.C u * Polynomial.X ^ l) ^ k =
            Polynomial.monomial (l * n)
              (∑ k ∈ Finset.range (n + 1), algebraMap A B (a k) * u ^ k) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hbk : (b k : A[X]) = Polynomial.monomial (l * (n - k)) (a k) := by
          simp [b, hk']
        have h1 : algebraMap R B[X] (b k) =
            Polynomial.monomial (l * (n - k)) (algebraMap A B (a k)) := by
          rw [reesPolyAlgebra_algebraMap_apply, hbk, Polynomial.map_monomial]
        have h2 : (Polynomial.C u * Polynomial.X ^ l) ^ k =
            Polynomial.monomial (l * k) (u ^ k) := by
          rw [mul_pow, ← map_pow, ← pow_mul, Polynomial.C_mul_X_pow_eq_monomial]
        have hexp : l * (n - k) + l * k = l * n := by
          rw [← mul_add, Nat.sub_add_cancel hk']
        rw [h1, h2, Polynomial.monomial_mul_monomial, hexp]
      rw [hev, hsum, map_zero]
    · ext1
      simp [b, han, Polynomial.monomial_zero_left]
    · intro i hi
      dsimp only [b]
      split_ifs
      exact (hmem i hi).2
  · intro hu
    rw [isNIntegralOver_iff] at hu ⊢
    obtain ⟨p, hsum, hpn, hp_mem⟩ := hu
    let a : ℕ → A := fun k => (p k : A[X]).coeff (l * (n - k))
    refine ⟨a, ?_, ?_, ?_⟩
    · have hcoeff :
          (∑ k ∈ Finset.range (n + 1),
              algebraMap R B[X] (p k) * (Polynomial.C u * Polynomial.X ^ l) ^ k).coeff (l * n) =
            0 := by
        rw [hsum, coeff_zero]
      rw [finsetSum_coeff] at hcoeff
      rw [← hcoeff]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hterm :
          algebraMap R B[X] (p k) * (Polynomial.C u * Polynomial.X ^ l) ^ k =
            ((p k : A[X]).map (algebraMap A B) * Polynomial.C (u ^ k)) *
              Polynomial.X ^ (l * k) := by
        rw [reesPolyAlgebra_algebraMap_apply, mul_pow, ← map_pow, ← pow_mul]
        ring
      have hle : l * k ≤ l * n := Nat.mul_le_mul_left l hk'
      have hsub : l * n - l * k = l * (n - k) := (Nat.mul_sub l n k).symm
      rw [hterm, Polynomial.coeff_mul_X_pow', ite_eq_left_iff.mpr fun h => absurd hle h, hsub,
        Polynomial.coeff_mul_C, Polynomial.coeff_map]
    · dsimp only [a]
      rw [hpn, Nat.sub_self, mul_zero]
      simp
    · intro i hi
      exact coeff_mem_mul_of_mem_map_reesAlgebra hI (hp_mem i hi) (l * (n - i))

end Helpers

/-! ## Section 3.1: The product of two ideal semifiltrations -/

section ProductSemifiltrations

/-- The constant sequence of full ideals `(fun _ ↦ ⊤)` is an ideal semifiltration of `A`. -/
theorem theorem10a (A : Type u) [CommRing A] :
    IsIdealSemifiltration (fun _ : ℕ ↦ (⊤ : Ideal A)) where
  zero_eq_top := rfl
  mul_le _ _ := by simp

/-- The pointwise product `(fun ρ ↦ I ρ * J ρ)` of two ideal semifiltrations of `A` is an
ideal semifiltration of `A`. -/
theorem theorem10b {A : Type u} [CommRing A] {I J : ℕ → Ideal A}
    (hI : IsIdealSemifiltration I) (hJ : IsIdealSemifiltration J) :
    IsIdealSemifiltration (fun ρ ↦ I ρ * J ρ) where
  zero_eq_top := by
    rw [hI.zero_eq_top, hJ.zero_eq_top, Ideal.top_mul]
  mul_le a b := by
    calc
      I a * J a * (I b * J b) = I a * I b * (J a * J b) := by ac_rfl
      _ ≤ I (a + b) * J (a + b) := Ideal.mul_mono (hI.mul_le a b) (hJ.mul_le a b)

end ProductSemifiltrations

/-! ## Section 3.2: Half-reduction and trivial ideal semifiltration -/

section HalfReduction

/-- Pushing an ideal semifiltration `(J τ)` of `A` forward into the Rees algebra
`semifiltrationReesAlgebra I hI` produces an ideal semifiltration of the Rees algebra. -/
theorem theorem11a {A : Type u} [CommRing A] {I : ℕ → Ideal A} (hI : IsIdealSemifiltration I)
    {J : ℕ → Ideal A} (hJ : IsIdealSemifiltration J) :
    IsIdealSemifiltration (fun τ ↦ (J τ).map (algebraMap A (semifiltrationReesAlgebra I hI))) :=
  lem_J (semifiltrationReesAlgebra I hI) J hJ

/-- Half-reduction: `u : B` is `n`-integral over `(A, (I_ρ * J_ρ)_{ρ})` if and only if
`C u * X : B[X]` is `n`-integral over `(A[(I_ρ) * X], (J_τ * A[(I_ρ) * X])_{τ})`. -/
theorem theorem11b {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    {I : ℕ → Ideal A} (hI : IsIdealSemifiltration I) {J : ℕ → Ideal A} {n : ℕ} {u : B} :
    IsNIntegralOver A B (fun ρ ↦ I ρ * J ρ) n u ↔
      @IsNIntegralOver (semifiltrationReesAlgebra I hI) B[X] _ _ (reesPolyAlgebra A B I hI)
        (fun τ ↦ (J τ).map (algebraMap A (semifiltrationReesAlgebra I hI))) n
        (Polynomial.C u * Polynomial.X) := by
  have h1 : (fun ρ ↦ I ρ * J ρ) = (fun ρ ↦ I (1 * ρ) * J ρ) := by
    funext ρ
    rw [one_mul]
  rw [h1, ← pow_one (Polynomial.X : B[X])]
  exact isNIntegralOver_mul_accel_iff hI

/-- An element `u : B` is `n`-integral over `(A, fun _ ↦ ⊤)` if and only if `u` is
`n`-integral over the ring `A`. -/
theorem theorem12 {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    {n : ℕ} {u : B} :
    IsNIntegralOver A B (fun _ : ℕ ↦ (⊤ : Ideal A)) n u ↔ IsNIntegral A B n u := by
  rw [isNIntegralOver_iff_exists_poly, isNIntegral_iff_condA, isNIntegralCondA_def]
  simp only [Submodule.mem_top, implies_true, and_true]

end HalfReduction

/-! ## Section 3.3: Base change and integrality of products -/

section ProductsOverSemifiltrations

/-- Base change of `n`-integrality over an ideal semifiltration: if `v : B'` is `n`-integral
over `(A, I)` and `A → A' → B'` is a scalar tower, then `v` is `n`-integral over
`(A', (I_ρ A')_{ρ})`. -/
theorem lem_I' {A : Type u} (A' : Type v) {B' : Type w} [CommRing A] [CommRing A'] [CommRing B']
    [Algebra A A'] [Algebra A' B'] [Algebra A B'] [IsScalarTower A A' B']
    {I : ℕ → Ideal A} (hI : IsIdealSemifiltration I) {v : B'} {n : ℕ}
    (hv : IsNIntegralOver A B' I n v) :
    IsNIntegralOver A' B' (fun ρ ↦ (I ρ).map (algebraMap A A')) n v := by
  let I' : ℕ → Ideal A' := fun ρ ↦ (I ρ).map (algebraMap A A')
  have hI' : IsIdealSemifiltration I' := lem_J A' I hI
  let R := semifiltrationReesAlgebra I hI
  let R' := semifiltrationReesAlgebra I' hI'
  let φ : R →+* R' :=
    { toFun := fun p =>
        ⟨(p : A[X]).map (algebraMap A A'),
          (mem_semifiltrationReesAlgebra_iff I' hI').mpr fun k => by
            rw [Polynomial.coeff_map]
            exact Ideal.mem_map_of_mem _ ((mem_semifiltrationReesAlgebra_iff I hI).mp p.2 k)⟩
      map_one' := by ext1; simp
      map_mul' := fun p q => by ext1; simp [Polynomial.map_mul]
      map_zero' := by ext1; simp
      map_add' := fun p q => by ext1; simp [Polynomial.map_add] }
  have hR :
      ∃ P : R[X], IsMonicOfFormalDegree P n ∧
        eval₂ (reesPolyAlgebra A B' I hI).algebraMap (Polynomial.C v * Polynomial.X) P = 0 := by
    let := reesPolyAlgebra A B' I hI
    exact (theorem7 hI).mp hv
  obtain ⟨P, hP, hPv⟩ := hR
  let := reesPolyAlgebra A' B' I' hI'
  refine (theorem7 hI').mpr ⟨P.map φ, isMonicOfFormalDegree_map φ hP, ?_⟩
  have hcomp :
      (algebraMap R' B'[X]).comp φ = (reesPolyAlgebra A B' I hI).algebraMap := by
    ext p : 1
    change ((p : A[X]).map (algebraMap A A')).map (algebraMap A' B') =
      (p : A[X]).map (algebraMap A B')
    rw [Polynomial.map_map]
    congr 1
    ext a
    exact (IsScalarTower.algebraMap_apply A A' B' a).symm
  rw [aeval_def, eval₂_map, hcomp]
  exact hPv

/-- If `x` is `m`-integral over `(A, I)` and `y` is `n`-integral over `(A, J)`, then `x * y` is
`(n * m)`-integral over `(A, (I_ρ * J_ρ)_{ρ})`. -/
theorem theorem13 {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    {I J : ℕ → Ideal A} (hI : IsIdealSemifiltration I) (hJ : IsIdealSemifiltration J)
    {m n : ℕ} {x y : B} (hx : IsNIntegralOver A B I m x)
    (hy : IsNIntegralOver A B J n y) :
    IsNIntegralOver A B (fun ρ ↦ I ρ * J ρ) (n * m) (x * y) := by
  let R := semifiltrationReesAlgebra I hI
  let := reesPolyAlgebra A B I hI
  have := reesPolyAlgebra_isScalarTower A B I hI
  have hx' : IsNIntegral R B[X] m (Polynomial.C x * Polynomial.X) := (theorem7 hI).mp hx
  have hy' :
      IsNIntegralOver R B[X] (fun τ ↦ (J τ).map (algebraMap A R)) n (Polynomial.C y) :=
    lem_I' R hJ (isNIntegralOver_C hy)
  have hJ' : IsIdealSemifiltration (fun τ ↦ (J τ).map (algebraMap A R)) := theorem11a hI hJ
  have hprod :
      IsNIntegralOver R B[X] (fun τ ↦ (J τ).map (algebraMap A R)) (m * n)
        (Polynomial.C y * (Polynomial.C x * Polynomial.X)) :=
    theorem8c hJ' hy' hx'
  have heq :
      Polynomial.C y * (Polynomial.C x * Polynomial.X) = Polynomial.C (x * y) * Polynomial.X := by
    rw [map_mul]
    ring
  rw [heq, mul_comm m n] at hprod
  exact (theorem11b hI).mpr hprod

end ProductsOverSemifiltrations

/-! ## Section 4.1–4.2: Accelerating ideal semifiltrations -/

section Acceleration

/-- The `λ`-acceleration `(fun ρ ↦ I (λ * ρ))` of an ideal semifiltration `I` is an ideal
semifiltration for any `λ : ℕ` (including `λ = 0`). -/
theorem theorem14 {A : Type u} [CommRing A] {I : ℕ → Ideal A} (hI : IsIdealSemifiltration I)
    (l : ℕ) :
    IsIdealSemifiltration (fun ρ ↦ I (l * ρ)) where
  zero_eq_top := by
    rw [mul_zero]
    exact hI.zero_eq_top
  mul_le a b := by
    rw [mul_add]
    exact hI.mul_le (l * a) (l * b)

/-- Pushing an ideal semifiltration `(J τ)` of `A` forward into `semifiltrationReesAlgebra I hI`
gives an ideal semifiltration of the Rees algebra. -/
theorem theorem15a {A : Type u} [CommRing A] {I : ℕ → Ideal A} (hI : IsIdealSemifiltration I)
    {J : ℕ → Ideal A} (hJ : IsIdealSemifiltration J) :
    IsIdealSemifiltration (fun τ ↦ (J τ).map (algebraMap A (semifiltrationReesAlgebra I hI))) :=
  theorem11a hI hJ

/-- Accelerated half-reduction: for any `λ : ℕ` (including `λ = 0`), `u : B` is `n`-integral
over `(A, (I_{λ * ρ} * J_ρ)_{ρ})` if and only if `C u * X ^ λ : B[X]` is `n`-integral over
`(A[(I_ρ) * X], (J_τ * A[(I_ρ) * X])_{τ})`. -/
theorem theorem15b {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    {I : ℕ → Ideal A} (hI : IsIdealSemifiltration I) {J : ℕ → Ideal A} {l n : ℕ} {u : B} :
    IsNIntegralOver A B (fun ρ ↦ I (l * ρ) * J ρ) n u ↔
      @IsNIntegralOver (semifiltrationReesAlgebra I hI) B[X] _ _ (reesPolyAlgebra A B I hI)
        (fun τ ↦ (J τ).map (algebraMap A (semifiltrationReesAlgebra I hI))) n
        (Polynomial.C u * Polynomial.X ^ l) :=
  isNIntegralOver_mul_accel_iff hI

/-- Accelerated Rees-algebra reduction: for any `λ : ℕ`, `u : B` is `n`-integral over
`(A, (I_{λ * ρ})_{ρ})` if and only if `C u * X ^ λ : B[X]` is `n`-integral over the Rees algebra
`semifiltrationReesAlgebra I hI`. -/
theorem theorem16 {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    {I : ℕ → Ideal A} (hI : IsIdealSemifiltration I) {l n : ℕ} {u : B} :
    IsNIntegralOver A B (fun ρ ↦ I (l * ρ)) n u ↔
      @IsNIntegral (semifiltrationReesAlgebra I hI) B[X] _ _ (reesPolyAlgebra A B I hI) n
        (Polynomial.C u * Polynomial.X ^ l) := by
  let R := semifiltrationReesAlgebra I hI
  let := reesPolyAlgebra A B I hI
  have h1 : (fun ρ ↦ I (l * ρ)) = (fun ρ ↦ I (l * ρ) * (⊤ : Ideal A)) := by
    funext ρ
    exact (Ideal.mul_top (I (l * ρ))).symm
  have h2 :
      (fun _ : ℕ ↦ (⊤ : Ideal A).map (algebraMap A R)) = (fun _ : ℕ ↦ (⊤ : Ideal R)) := by
    funext _
    exact Ideal.map_top _
  rw [h1, theorem15b hI]
  change IsNIntegralOver R B[X] (fun _ ↦ (⊤ : Ideal A).map (algebraMap A R)) n
      (Polynomial.C u * Polynomial.X ^ l) ↔
    IsNIntegral R B[X] n (Polynomial.C u * Polynomial.X ^ l)
  rw [h2, theorem12]

/-- Given a degree-`n` polynomial relation `∑ i ≤ n, a i * v ^ i = 0` (`0 < n`) with
`a i ∈ I (n - i)` for all `i ≤ n`, and `k ≤ n`, the truncated shifted expression
`∑ i ≤ n - k, a (i + k) * v ^ i` is `n`-integral over `(A, (I_{(n - k) * ρ})_{ρ})`. -/
theorem theorem17 {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    {I : ℕ → Ideal A} (hI : IsIdealSemifiltration I) {n k : ℕ} (hn : 0 < n) {v : B}
    {a : ℕ → A} (hsum : ∑ i ∈ Finset.range (n + 1), algebraMap A B (a i) * v ^ i = 0)
    (ha : ∀ i ≤ n, a i ∈ I (n - i)) (hk : k ≤ n) :
    IsNIntegralOver A B (fun ρ ↦ I ((n - k) * ρ)) n
      (∑ i ∈ Finset.range (n - k + 1), algebraMap A B (a (i + k)) * v ^ i) := by
  let R := semifiltrationReesAlgebra I hI
  let := reesPolyAlgebra A B I hI
  let u : B := ∑ i ∈ Finset.range (n - k + 1), algebraMap A B (a (i + k)) * v ^ i
  let b : ℕ → R := fun i =>
    if hi : i ≤ n then
      ⟨Polynomial.monomial (n - i) (a i),
        (monomial_mem_semifiltrationReesAlgebra_iff I hI).mpr (ha i hi)⟩
    else 0
  have hb_sum :
      ∑ i ∈ Finset.range (n + 1), algebraMap R B[X] (b i) * (Polynomial.C v * Polynomial.X) ^ i =
        0 := by
    have hev :
        ∑ i ∈ Finset.range (n + 1), algebraMap R B[X] (b i) * (Polynomial.C v * Polynomial.X) ^ i =
          Polynomial.monomial n (∑ i ∈ Finset.range (n + 1), algebraMap A B (a i) * v ^ i) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hbi : (b i : A[X]) = Polynomial.monomial (n - i) (a i) := by
        simp [b, hi']
      have h1 : algebraMap R B[X] (b i) =
          Polynomial.monomial (n - i) (algebraMap A B (a i)) := by
        rw [reesPolyAlgebra_algebraMap_apply, hbi, Polynomial.map_monomial]
      have h2 : (Polynomial.C v * Polynomial.X) ^ i = Polynomial.monomial i (v ^ i) := by
        rw [mul_pow, ← map_pow, Polynomial.C_mul_X_pow_eq_monomial]
      rw [h1, h2, Polynomial.monomial_mul_monomial, Nat.sub_add_cancel hi']
    rw [hev, hsum, map_zero]
  have hthm2 := theorem2 hn hb_sum hk
  have hshift :
      ∑ i ∈ Finset.range (n - k + 1),
          algebraMap R B[X] (b (i + k)) * (Polynomial.C v * Polynomial.X) ^ i =
        Polynomial.C u * Polynomial.X ^ (n - k) := by
    have hterms :
        ∑ i ∈ Finset.range (n - k + 1),
            algebraMap R B[X] (b (i + k)) * (Polynomial.C v * Polynomial.X) ^ i =
          ∑ i ∈ Finset.range (n - k + 1),
            Polynomial.monomial (n - k) (algebraMap A B (a (i + k)) * v ^ i) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i < n - k + 1 := Finset.mem_range.mp hi
      have hik : i + k ≤ n := by omega
      have hbi : (b (i + k) : A[X]) = Polynomial.monomial (n - (i + k)) (a (i + k)) := by
        simp [b, hik]
      have h1 : algebraMap R B[X] (b (i + k)) =
          Polynomial.monomial (n - (i + k)) (algebraMap A B (a (i + k))) := by
        rw [reesPolyAlgebra_algebraMap_apply, hbi, Polynomial.map_monomial]
      have h2 : (Polynomial.C v * Polynomial.X) ^ i = Polynomial.monomial i (v ^ i) := by
        rw [mul_pow, ← map_pow, Polynomial.C_mul_X_pow_eq_monomial]
      have hexp : n - (i + k) + i = n - k := by omega
      rw [h1, h2, Polynomial.monomial_mul_monomial, hexp]
    rw [hterms, ← map_sum, ← Polynomial.C_mul_X_pow_eq_monomial]
  rw [hshift] at hthm2
  exact (theorem16 hI).mpr hthm2

end Acceleration

/-! ## Non-vacuity benchmarks -/

section Benchmarks

/-- Concrete non-vacuity benchmark for `theorem13`: in `ℤ√2`, `2 * √2` is `2`-integral over
`(ℤ, (2ℤ)^ρ)` and `3` is `1`-integral over `(ℤ, (3ℤ)^ρ)`, so their product `6 * √2` is
`2`-integral over `(ℤ, (6ℤ)^ρ)`. -/
theorem theorem13_sqrtd_benchmark :
    IsNIntegralOver ℤ (ℤ√2) (fun ρ ↦ (Ideal.span {(6 : ℤ)}) ^ ρ) 2 (6 * Zsqrtd.sqrtd) := by
  let I : ℕ → Ideal ℤ := fun ρ ↦ (Ideal.span {(2 : ℤ)}) ^ ρ
  let J : ℕ → Ideal ℤ := fun ρ ↦ (Ideal.span {(3 : ℤ)}) ^ ρ
  have hI : IsIdealSemifiltration I := isIdealSemifiltration_pow (Ideal.span {(2 : ℤ)})
  have hJ : IsIdealSemifiltration J := isIdealSemifiltration_pow (Ideal.span {(3 : ℤ)})
  have hx : IsNIntegralOver ℤ (ℤ√2) I 2 (2 * Zsqrtd.sqrtd) :=
    isNIntegralOver_two_mul_sqrtd_two
  have hy : IsNIntegralOver ℤ (ℤ√2) J 1 (algebraMap ℤ (ℤ√2) 3) := by
    rw [theorem8a hJ]
    refine ⟨3, ?_, rfl⟩
    dsimp only [J]
    rw [pow_one]
    exact Ideal.subset_span rfl
  have hprod := theorem13 hI hJ hx hy
  have hIJ : (fun ρ ↦ I ρ * J ρ) = (fun ρ ↦ (Ideal.span {(6 : ℤ)}) ^ ρ) := by
    funext ρ
    dsimp only [I, J]
    rw [← mul_pow, Ideal.span_singleton_mul_span_singleton]
    norm_num
  have hval : 2 * Zsqrtd.sqrtd * algebraMap ℤ (ℤ√2) 3 = 6 * Zsqrtd.sqrtd := by
    ext <;> simp
  rw [hIJ, hval, one_mul] at hprod
  exact hprod

/-- Concrete non-vacuity benchmark for `theorem16`: over the Rees algebra of `(2ℤ)^ρ`,
`C (4 * √2) * X ^ 2` in `(ℤ√2)[X]` is `2`-integral. -/
theorem theorem16_sqrtd_benchmark :
    let I : ℕ → Ideal ℤ := fun ρ ↦ (Ideal.span {(2 : ℤ)}) ^ ρ
    let hI : IsIdealSemifiltration I := isIdealSemifiltration_pow (Ideal.span {(2 : ℤ)})
    @IsNIntegral (semifiltrationReesAlgebra I hI) (ℤ√2)[X] _ _
      (reesPolyAlgebra ℤ (ℤ√2) I hI) 2 (Polynomial.C (4 * Zsqrtd.sqrtd) * Polynomial.X ^ 2) := by
  intro I hI
  let J : ℕ → Ideal ℤ := fun ρ ↦ (Ideal.span {(2 : ℤ)}) ^ ρ
  have hJ : IsIdealSemifiltration J := isIdealSemifiltration_pow (Ideal.span {(2 : ℤ)})
  have hx : IsNIntegralOver ℤ (ℤ√2) J 2 (2 * Zsqrtd.sqrtd) :=
    isNIntegralOver_two_mul_sqrtd_two
  have hy : IsNIntegralOver ℤ (ℤ√2) J 1 (algebraMap ℤ (ℤ√2) 2) := by
    rw [theorem8a hJ]
    refine ⟨2, ?_, rfl⟩
    dsimp only [J]
    rw [pow_one]
    exact Ideal.subset_span rfl
  have hprod := theorem13 hJ hJ hx hy
  have hJJ : (fun ρ ↦ J ρ * J ρ) = (fun ρ ↦ I (2 * ρ)) := by
    funext ρ
    dsimp only [I, J]
    rw [← pow_add, two_mul]
  have hval : 2 * Zsqrtd.sqrtd * algebraMap ℤ (ℤ√2) 2 = 4 * Zsqrtd.sqrtd := by
    ext <;> simp
  rw [hJJ, hval, one_mul] at hprod
  exact (theorem16 hI).mp hprod

/-- Concrete non-vacuity benchmark for `theorem17`: applying `theorem17` to the relation
`(2√2)^3 + 2(2√2)^2 - 8(2√2) - 16 = 0` with `n = 3` and `k = 1` shows that `4 * √2` is
`3`-integral over `(ℤ, (2ℤ)^(2ρ))`. -/
theorem theorem17_sqrtd_benchmark :
    IsNIntegralOver ℤ (ℤ√2) (fun ρ ↦ (Ideal.span {(2 : ℤ)}) ^ (2 * ρ)) 3 (4 * Zsqrtd.sqrtd) := by
  let I : ℕ → Ideal ℤ := fun ρ ↦ (Ideal.span {(2 : ℤ)}) ^ ρ
  have hI : IsIdealSemifiltration I := isIdealSemifiltration_pow (Ideal.span {(2 : ℤ)})
  let a : ℕ → ℤ := fun i =>
    if i = 0 then -16 else if i = 1 then -8 else if i = 2 then 2 else if i = 3 then 1 else 0
  have hsum :
      ∑ i ∈ Finset.range (3 + 1), algebraMap ℤ (ℤ√2) (a i) * (2 * Zsqrtd.sqrtd) ^ i = 0 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    ext <;> simp [a, pow_succ]
  have ha : ∀ i ≤ 3, a i ∈ I (3 - i) := by
    intro i hi
    rcases i with _ | _ | _ | _ | i
    · dsimp only [a, I]
      rw [Nat.sub_zero, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      norm_num
    · dsimp only [a, I]
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      norm_num
    · dsimp only [a, I]
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      norm_num
    · dsimp only [a, I]
      rw [Nat.sub_self, pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
    · omega
  have hthm := theorem17 hI (n := 3) (k := 1) (by decide) hsum ha (by decide)
  have hu :
      ∑ i ∈ Finset.range (3 - 1 + 1), algebraMap ℤ (ℤ√2) (a (i + 1)) * (2 * Zsqrtd.sqrtd) ^ i =
        4 * Zsqrtd.sqrtd := by
    simp only [Nat.reduceSub, Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add]
    ext <;> simp [a, pow_succ]
  rw [hu] at hthm
  exact hthm

/-- Concrete boundary benchmark for `theorem16` and `theorem12` at acceleration `λ = 0`:
`C √2 * X ^ 0` in `(ℤ√2)[X]` is `2`-integral over the Rees algebra of `(2ℤ)^ρ`, matching
`2`-integrality of `√2` over `(ℤ, fun _ ↦ ⊤)`. -/
theorem theorem16_zero_sqrtd_benchmark :
    let I : ℕ → Ideal ℤ := fun ρ ↦ (Ideal.span {(2 : ℤ)}) ^ ρ
    let hI : IsIdealSemifiltration I := isIdealSemifiltration_pow (Ideal.span {(2 : ℤ)})
    @IsNIntegral (semifiltrationReesAlgebra I hI) (ℤ√2)[X] _ _
      (reesPolyAlgebra ℤ (ℤ√2) I hI) 2
      (Polynomial.C Zsqrtd.sqrtd * Polynomial.X ^ 0) := by
  intro I hI
  have htop : (fun ρ ↦ I (0 * ρ)) = (fun _ : ℕ ↦ (⊤ : Ideal ℤ)) := by
    funext ρ
    rw [zero_mul]
    exact hI.zero_eq_top
  have h0 : IsNIntegralOver ℤ (ℤ√2) (fun ρ ↦ I (0 * ρ)) 2 Zsqrtd.sqrtd := by
    rw [htop, theorem12]
    exact isNIntegral_sqrtd_two
  exact (theorem16 hI).mp h0

end Benchmarks

end Papers.arxiv_1907_06125

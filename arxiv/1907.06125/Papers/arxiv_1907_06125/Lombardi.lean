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
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Finset.Interval
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Mathlib.RingTheory.Adjoin.Basic
public import Papers.arxiv_1907_06125.RingIntegrality
public import Papers.arxiv_1907_06125.Semifiltration

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.Tactic.Ring

/-!
# On a lemma by Lombardi (§5)

This file formalizes Section 5 (`integrality-merged.tex`, lines 4576–6140) of Darij Grinberg's
paper *"Integrality over ideal semifiltrations"* (`arXiv:1907.06125v1`, 2019-07-13), under
standard Lean axioms.

## Main declarations

- `lemma18`, `lemma19`, `lemma20`: Lombardi-type submodule-product criteria for `n`-integrality
  and extraction of a bounded power span from `n`-integrality over `A[x]` (Lemmas 5.1–5.3).
- `theorem21`, `theorem22`: integrality over `A[x]` and `A[y]` implies integrality over `A`
  when `xy ∈ A`, and over `A[xy]` unconditionally (Theorems 5.4–5.5).
- `lem_N_a`, `lem_N_b`, `theorem23a`, `theorem23b`: generalization to ideal semifiltrations via
  the Rees algebra `semifiltrationReesAlgebra` (Theorem 5.6, Lemma 5.7).
- `corollary3_second_proof`: second proof of Corollary 1.12 (`corollary3`) via Lemma 5.1
  (`lemma18`).
- Concrete non-vacuity benchmarks (`theorem21_sqrtd_two_benchmark`, `theorem22_rat_benchmark`,
  `theorem23b_rat_benchmark`).

## Source correspondence

Formalized from `integrality-merged.tex` (`arXiv:1907.06125v1`), lines 4576–6140:
- §5.1 (Lemmas 5.1–5.3): `lemma18`, `lemma19`, `lemma20`.
- §5.2 (Theorems 5.4–5.5): `theorem21`, `theorem22`.
- §5.3 (Theorem 5.6, Lemma 5.7): `theorem23a`, `theorem23b`, `lem_N_a`, `lem_N_b`.
- §5.4 (Second proof of Corollary 1.12): `corollary3_second_proof`.

## Formalization notes

See `README.md` (`## Formalization Notes`). No discrepancies were found in Section 5.
-/

public section

namespace Papers.arxiv_1907_06125

open Polynomial

universe u v

/-! ## Section 5.1: A lemma on products of powers -/

section ProductsOfPowers

private lemma mul_span_mul_span_mem {A : Type u} {B : Type v} [CommRing A] [CommRing B]
    [Algebra A B] {U : Submodule A B} {u x l r : B} {S₁ S₂ : Set ℕ} {z : B}
    (hz : z ∈ Submodule.span A ((u ^ ·) '' S₁) * Submodule.span A ((x ^ ·) '' S₂))
    (hgen : ∀ a ∈ S₁, ∀ b ∈ S₂, l * (u ^ a * x ^ b) * r ∈ U) :
    l * z * r ∈ U := by
  refine Submodule.mul_induction_on hz ?_ ?_
  · intro p hp q hq
    induction hp using Submodule.span_induction with
    | mem _ ha =>
      rcases ha with ⟨a, ha, rfl⟩
      induction hq using Submodule.span_induction with
      | mem _ hb =>
        rcases hb with ⟨b, hb, rfl⟩
        exact hgen a ha b hb
      | zero => simp [U.zero_mem]
      | add q₁ q₂ _ _ hq₁ hq₂ =>
        simp only [mul_add, add_mul]
        exact U.add_mem hq₁ hq₂
      | smul c q _ hq' =>
        simp only [mul_smul_comm, smul_mul_assoc]
        exact U.smul_mem c hq'
    | zero => simp [U.zero_mem]
    | add p₁ p₂ _ _ hp₁ hp₂ =>
      simp only [mul_add, add_mul]
      exact U.add_mem hp₁ hp₂
    | smul c p _ hp' =>
      simp only [mul_smul_comm, smul_mul_assoc]
      exact U.smul_mem c hp'
  · intro z₁ z₂ hz₁ hz₂
    simp only [mul_add, add_mul]
    exact U.add_mem hz₁ hz₂

private lemma mul_right_mem_submodule_mul {A : Type u} {B : Type v} [CommRing A] [CommRing B]
    [Algebra A B] {P Q Q' : Submodule A B} {r z : B} (hz : z ∈ P * Q)
    (hQ : ∀ q ∈ Q, q * r ∈ Q') :
    z * r ∈ P * Q' := by
  refine Submodule.mul_induction_on hz ?_ ?_
  · intro p hp q hq
    rw [mul_assoc]
    exact Submodule.mul_mem_mul hp (hQ q hq)
  · intro z₁ z₂ hz₁ hz₂
    rw [add_mul]
    exact Submodule.add_mem _ hz₁ hz₂

/-- If `u ^ n ∈ ⟨u^0, ..., u^{n-1}⟩_A · ⟨x^0, ..., x^ν⟩_A` and `u ^ m * x ^ μ` lies in
`⟨u^0, ..., u^{m-1}⟩_A · ⟨x^0, ..., x^μ⟩_A + ⟨u^0, ..., u^m⟩_A · ⟨x^0, ..., x^{μ-1}⟩_A`
with `0 < μ + ν`, then `u` is `(n * μ + m * ν)`-integral over `A`. -/
theorem lemma18 {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    {x u : B} {m n μ ν : ℕ} (hμν : 0 < μ + ν)
    (hu : u ^ n ∈ Submodule.span A ((u ^ ·) '' (Finset.range n : Set ℕ)) *
      Submodule.span A ((x ^ ·) '' (Finset.range (ν + 1) : Set ℕ)))
    (hux : u ^ m * x ^ μ ∈
      Submodule.span A ((u ^ ·) '' (Finset.range m : Set ℕ)) *
          Submodule.span A ((x ^ ·) '' (Finset.range (μ + 1) : Set ℕ)) +
        Submodule.span A ((u ^ ·) '' (Finset.range (m + 1) : Set ℕ)) *
          Submodule.span A ((x ^ ·) '' (Finset.range μ : Set ℕ))) :
    IsNIntegral A B (n * μ + m * ν) u := by
  let S : Finset (ℕ × ℕ) :=
    (Finset.range n ×ˢ Finset.range μ) ∪ (Finset.range m ×ˢ Finset.Ico μ (μ + ν))
  have hdisj : Disjoint (Finset.range n ×ˢ Finset.range μ)
      (Finset.range m ×ˢ Finset.Ico μ (μ + ν)) := by
    rw [Finset.disjoint_left]
    rintro ⟨i, j⟩ h₁ h₂
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at h₁ h₂
    omega
  have hcard : S.card = n * μ + m * ν := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product,
      Finset.card_range, Finset.card_range, Finset.card_range, Nat.card_Ico]
    simp
  let gen : S → B := fun p => u ^ p.1.1 * x ^ p.1.2
  let U : Submodule A B := Submodule.span A (Set.range gen)
  have hgen : IsNGenerated A (n * μ + m * ν) U :=
    isNGenerated_submodule_of_fintype gen (by simp [hcard]) rfl
  have hS_mem : ∀ p ∈ S, u ^ p.1 * x ^ p.2 ∈ U := fun p hp =>
    Submodule.subset_span ⟨⟨p, hp⟩, rfl⟩
  have hind : ∀ i : ℕ, ∀ j : ℕ, j < μ + ν → u ^ i * x ^ j ∈ U := by
    intro i
    induction i using Nat.strongRecOn with
    | ind I hi =>
      intro j
      induction j using Nat.strongRecOn with
      | ind J hj =>
        intro hJ
        rcases lt_or_ge J μ with hJμ | hμJ
        · rcases lt_or_ge I n with hIn | hnI
          · refine hS_mem (I, J) ?_
            exact Finset.mem_union_left _
              (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hIn, Finset.mem_range.mpr hJμ⟩)
          · have hsplit : u ^ I * x ^ J = u ^ (I - n) * u ^ n * x ^ J := by
              rw [← pow_add, Nat.sub_add_cancel hnI]
            rw [hsplit]
            refine mul_span_mul_span_mem hu fun a ha b hb => ?_
            simp only [Finset.mem_coe, Finset.mem_range] at ha hb
            have hpow : u ^ (I - n) * (u ^ a * x ^ b) * x ^ J =
                u ^ (I - n + a) * x ^ (b + J) := by
              rw [pow_add, pow_add]
              ring
            rw [hpow]
            exact hi _ (by omega) _ (by omega)
        · rcases lt_or_ge I m with hIm | hmI
          · refine hS_mem (I, J) ?_
            exact Finset.mem_union_right _ (Finset.mem_product.mpr
              ⟨Finset.mem_range.mpr hIm, Finset.mem_Ico.mpr ⟨hμJ, hJ⟩⟩)
          · have hsplit : u ^ I * x ^ J = u ^ (I - m) * (u ^ m * x ^ μ) * x ^ (J - μ) := by
              calc
                u ^ I * x ^ J = (u ^ (I - m) * u ^ m) * (x ^ μ * x ^ (J - μ)) := by
                  rw [← pow_add, Nat.sub_add_cancel hmI, ← pow_add, Nat.add_sub_cancel' hμJ]
                _ = u ^ (I - m) * (u ^ m * x ^ μ) * x ^ (J - μ) := by ring
            rw [hsplit]
            obtain ⟨z₁, hz₁, z₂, hz₂, hsum⟩ := Submodule.mem_sup.mp hux
            rw [← hsum, mul_add, add_mul]
            refine U.add_mem ?_ ?_
            · refine mul_span_mul_span_mem hz₁ fun a ha b hb => ?_
              simp only [Finset.mem_coe, Finset.mem_range] at ha hb
              have hpow : u ^ (I - m) * (u ^ a * x ^ b) * x ^ (J - μ) =
                  u ^ (I - m + a) * x ^ (b + (J - μ)) := by
                rw [pow_add, pow_add]
                ring
              rw [hpow]
              exact hi _ (by omega) _ (by omega)
            · refine mul_span_mul_span_mem hz₂ fun a ha b hb => ?_
              simp only [Finset.mem_coe, Finset.mem_range] at ha hb
              have hpow : u ^ (I - m) * (u ^ a * x ^ b) * x ^ (J - μ) =
                  u ^ (I - m + a) * x ^ (b + (J - μ)) := by
                rw [pow_add, pow_add]
                ring
              rw [hpow]
              have hle : I - m + a ≤ I := by omega
              rcases lt_or_eq_of_le hle with hlt | heq
              · exact hi _ hlt _ (by omega)
              · rw [heq]
                exact hj _ (by omega) (by omega)
  rw [isNIntegral_iff_condC]
  refine ⟨U, hgen, ?_, ?_⟩
  · simpa using hind 0 0 hμν
  · intro z hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨p, rfl⟩
      have hpS := p.2
      have hjlt : p.1.2 < μ + ν := by
        simp only [S, Finset.mem_union, Finset.mem_product, Finset.mem_range, Finset.mem_Ico]
          at hpS
        omega
      have hmul : u * gen p = u ^ (p.1.1 + 1) * x ^ p.1.2 := by
        dsimp only [gen]
        rw [pow_succ']
        ring
      rw [hmul]
      exact hind (p.1.1 + 1) p.1.2 hjlt
    · rw [mul_zero]
      exact U.zero_mem
    · intro z₁ z₂ _ _ hz₁ hz₂
      rw [mul_add]
      exact U.add_mem hz₁ hz₂
    · intro r z _ hzU
      rw [Algebra.smul_def, mul_left_comm, ← Algebra.smul_def]
      exact U.smul_mem r hzU

/-- Variant of `lemma18` with complementary elements `x, y : B` satisfying `xy ∈ A`. -/
theorem lemma19 {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    {x y : B} (hxy : x * y ∈ Set.range (algebraMap A B)) {m n μ ν : ℕ} (hμν : 0 < μ + ν)
    {u : B}
    (hu₁ : u ^ n ∈ Submodule.span A ((u ^ ·) '' (Finset.range n : Set ℕ)) *
      Submodule.span A ((x ^ ·) '' (Finset.range (ν + 1) : Set ℕ)))
    (hu₂ : u ^ m ∈
      Submodule.span A ((u ^ ·) '' (Finset.range m : Set ℕ)) *
          Submodule.span A ((y ^ ·) '' (Finset.range (μ + 1) : Set ℕ)) +
        Submodule.span A ((u ^ ·) '' (Finset.range (m + 1) : Set ℕ)) *
          Submodule.span A ((y ^ ·) '' (Finset.Icc 1 μ : Set ℕ))) :
    IsNIntegral A B (n * μ + m * ν) u := by
  obtain ⟨a, ha⟩ := hxy
  have hpow_xy : ∀ i ≤ μ, y ^ i * x ^ μ = (a ^ i) • x ^ (μ - i) := by
    intro i hi
    calc
      y ^ i * x ^ μ = y ^ i * (x ^ i * x ^ (μ - i)) := by
        rw [← pow_add, Nat.add_sub_cancel' hi]
      _ = (x * y) ^ i * x ^ (μ - i) := by
        rw [mul_pow]
        ring
      _ = (algebraMap A B (a ^ i)) * x ^ (μ - i) := by
        rw [← ha, map_pow]
      _ = (a ^ i) • x ^ (μ - i) := (Algebra.smul_def _ _).symm
  have hL : ∀ q ∈ Submodule.span A ((y ^ ·) '' (Finset.range (μ + 1) : Set ℕ)),
      q * x ^ μ ∈ Submodule.span A ((x ^ ·) '' (Finset.range (μ + 1) : Set ℕ)) := by
    intro q hq
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
    · rintro _ ⟨i, hi, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_range] at hi
      rw [hpow_xy i (Nat.lt_succ_iff.mp hi)]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨μ - i, by simp, rfl⟩)
    · rw [zero_mul]
      exact Submodule.zero_mem _
    · intro q₁ q₂ _ _ hq₁ hq₂
      rw [add_mul]
      exact Submodule.add_mem _ hq₁ hq₂
    · intro c q _ hq'
      rw [smul_mul_assoc]
      exact Submodule.smul_mem _ c hq'
  have hR : ∀ q ∈ Submodule.span A ((y ^ ·) '' (Finset.Icc 1 μ : Set ℕ)),
      q * x ^ μ ∈ Submodule.span A ((x ^ ·) '' (Finset.range μ : Set ℕ)) := by
    intro q hq
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
    · rintro _ ⟨i, hi, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_Icc] at hi
      rw [hpow_xy i hi.2]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨μ - i, by simp; omega, rfl⟩)
    · rw [zero_mul]
      exact Submodule.zero_mem _
    · intro q₁ q₂ _ _ hq₁ hq₂
      rw [add_mul]
      exact Submodule.add_mem _ hq₁ hq₂
    · intro c q _ hq'
      rw [smul_mul_assoc]
      exact Submodule.smul_mem _ c hq'
  obtain ⟨z₁, hz₁, z₂, hz₂, hsum⟩ := Submodule.mem_sup.mp hu₂
  have hux : u ^ m * x ^ μ ∈
      Submodule.span A ((u ^ ·) '' (Finset.range m : Set ℕ)) *
          Submodule.span A ((x ^ ·) '' (Finset.range (μ + 1) : Set ℕ)) +
        Submodule.span A ((u ^ ·) '' (Finset.range (m + 1) : Set ℕ)) *
          Submodule.span A ((x ^ ·) '' (Finset.range μ : Set ℕ)) := by
    rw [← hsum, add_mul]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (mul_right_mem_submodule_mul hz₁ hL))
      (Submodule.mem_sup_right (mul_right_mem_submodule_mul hz₂ hR))
  exact lemma18 hμν hu₁ hux

/-- If `u` is `n`-integral over `A[x]`, then there exists `ν > 0` such that
`u ^ n ∈ ⟨u^0, ..., u^{n-1}⟩_A · ⟨x^0, ..., x^ν⟩_A`. -/
theorem lemma20 {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    {x : B} {n : ℕ} {u : B} (hu : IsNIntegral (Algebra.adjoin A {x}) B n u) :
    ∃ ν : ℕ, 0 < ν ∧
      u ^ n ∈ Submodule.span A ((u ^ ·) '' (Finset.range n : Set ℕ)) *
        Submodule.span A ((x ^ ·) '' (Finset.range (ν + 1) : Set ℕ)) := by
  obtain ⟨P, hP, hPu⟩ := hu
  obtain ⟨a, rfl⟩ := isMonicOfFormalDegree_iff_exists_coeffs.mp hP
  have hrel : u ^ n + ∑ k : Fin n, (a k : B) * u ^ k.val = 0 := by
    simpa [aeval_def, eval₂_add, eval₂_finsetSum, eval₂_pow, eval₂_X, eval₂_mul, eval₂_C] using hPu
  have hun : u ^ n = -∑ k : Fin n, (a k : B) * u ^ k.val :=
    eq_neg_of_add_eq_zero_left hrel
  have hpoly : ∀ k : Fin n, ∃ Q : A[X], aeval x Q = (a k : B) := by
    intro k
    let ak : B := a k
    have hk : ak ∈ Algebra.adjoin A {x} := (a k).2
    rwa [Algebra.adjoin_singleton_eq_range_aeval] at hk
  choose Q hQ using hpoly
  let ν : ℕ := (Finset.univ.sup fun k : Fin n => (Q k).natDegree) ⊔ 1
  have hν_pos : 0 < ν := lt_of_lt_of_le Nat.zero_lt_one le_sup_right
  refine ⟨ν, hν_pos, ?_⟩
  have ha_mem : ∀ k : Fin n,
      (a k : B) ∈ Submodule.span A ((x ^ ·) '' (Finset.range (ν + 1) : Set ℕ)) := by
    intro k
    have hdeg_le : (Q k).natDegree ≤ ν :=
      le_trans (Finset.le_sup (f := fun j : Fin n => (Q j).natDegree) (Finset.mem_univ k))
        le_sup_left
    rw [← hQ k, aeval_def, Polynomial.as_sum_range_C_mul_X_pow' (Q k) (Nat.lt_succ_of_le hdeg_le),
      eval₂_finsetSum]
    refine Submodule.sum_mem _ fun i hi => ?_
    rw [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  rw [hun]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun k _ => ?_)
  have huk : u ^ k.val ∈ Submodule.span A ((u ^ ·) '' (Finset.range n : Set ℕ)) :=
    Submodule.subset_span ⟨k.val, Finset.mem_coe.mpr (Finset.mem_range.mpr k.isLt), rfl⟩
  have hprod : (a k : B) * u ^ k.val = u ^ k.val * (a k : B) := mul_comm _ _
  rw [hprod]
  exact Submodule.mul_mem_mul huk (ha_mem k)

end ProductsOfPowers

/-! ## Section 5.2: Integrality over `A[x]` and `A[y]` implies integrality over `A[xy]` -/

section AdjoinIntersection

/-- If `xy ∈ A` and `u` is `n`-integral over `A[x]` and `m`-integral over `A[y]`, then `u` is
`l`-integral over `A` for some `l : ℕ`. -/
theorem theorem21 {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    {x y : B} (hxy : x * y ∈ Set.range (algebraMap A B)) {m n : ℕ} {u : B}
    (hx : IsNIntegral (Algebra.adjoin A {x}) B n u)
    (hy : IsNIntegral (Algebra.adjoin A {y}) B m u) :
    ∃ l : ℕ, IsNIntegral A B l u := by
  obtain ⟨ν, hν, hu₁⟩ := lemma20 hx
  obtain ⟨μ, hμ, hu₂⟩ := lemma20 hy
  refine ⟨n * μ + m * ν, lemma19 hxy (Nat.add_pos_left hμ ν) hu₁ ?_⟩
  exact Submodule.mem_sup_left hu₂

private lemma isNIntegral_adjoin_adjoin_of_adjoin {A : Type u} {B : Type v} [CommRing A]
    [CommRing B] [Algebra A B] {x z u : B} {n : ℕ}
    (hx : IsNIntegral (Algebra.adjoin A {x}) B n u) :
    IsNIntegral (Algebra.adjoin (Algebra.adjoin A {z}) {x}) B n u := by
  let S₁ := Algebra.adjoin A {x}
  let C := Algebra.adjoin A {z}
  let S₂ := Algebra.adjoin C {x}
  have hle : (S₁ : Set B) ⊆ (S₂ : Set B) := by
    have hsub : S₁ ≤ S₂.restrictScalars A := by
      refine Algebra.adjoin_le ?_
      rintro _ rfl
      exact Algebra.subset_adjoin rfl
    exact hsub
  let f : S₁ →+* S₂ := (S₁.val.toRingHom).codRestrict S₂.toSubring fun a => hle a.2
  let := f.toAlgebra
  have : IsScalarTower S₁ S₂ B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact lem_I S₂ hx

/-- If `u` is `n`-integral over `A[x]` and `m`-integral over `A[y]`, then `u` is `l`-integral
over `A[xy]` for some `l : ℕ`. -/
theorem theorem22 {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    {x y : B} {m n : ℕ} {u : B}
    (hx : IsNIntegral (Algebra.adjoin A {x}) B n u)
    (hy : IsNIntegral (Algebra.adjoin A {y}) B m u) :
    ∃ l : ℕ, IsNIntegral (Algebra.adjoin A {x * y}) B l u := by
  let C := Algebra.adjoin A {x * y}
  have hx' : IsNIntegral (Algebra.adjoin C {x}) B n u :=
    isNIntegral_adjoin_adjoin_of_adjoin hx
  have hy' : IsNIntegral (Algebra.adjoin C {y}) B m u :=
    isNIntegral_adjoin_adjoin_of_adjoin hy
  have hxy : x * y ∈ Set.range (algebraMap C B) :=
    ⟨⟨x * y, Algebra.subset_adjoin rfl⟩, rfl⟩
  exact theorem21 hxy hx' hy'

end AdjoinIntersection

/-! ## Section 5.3: Generalization to ideal semifiltrations -/

section SemifiltrationLombardi

/-- Inside `(A[v])[Y]`, the Rees algebra of `(I_ρ A[v])` equals `(A[(I_ρ) * Y])[v]`. -/
theorem lem_N_a {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    (I : ℕ → Ideal A) (hI : IsIdealSemifiltration I) (v : B) :
    let := reesPolyAlgebra A (Algebra.adjoin A {v}) I hI
    have := reesPolyAlgebra_isScalarTower A (Algebra.adjoin A {v}) I hI
    (semifiltrationReesAlgebra
        (fun ρ ↦ (I ρ).map (algebraMap A (Algebra.adjoin A {v})))
        (theorem9a I hI v)).restrictScalars A =
      (Algebra.adjoin (semifiltrationReesAlgebra I hI)
        {(Polynomial.C (⟨v, Algebra.subset_adjoin rfl⟩ : Algebra.adjoin A {v}) :
          (Algebra.adjoin A {v})[X])}).restrictScalars A :=
  semifiltrationReesAlgebra_adjoin_eq_adjoin I hI v

/-- An element `u : B` is `n`-integral over `(A[v], (I_ρ A[v]))` if and only if `C u * X` in
`B[X]` is `n`-integral over `(A[(I_ρ) * Y])[v]`. -/
theorem lem_N_b {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    {I : ℕ → Ideal A} (hI : IsIdealSemifiltration I) (v u : B) (n : ℕ) :
    IsNIntegralOver (Algebra.adjoin A {v}) B
        (fun ρ ↦ (I ρ).map (algebraMap A (Algebra.adjoin A {v}))) n u ↔
      let := reesPolyAlgebra A B I hI
      IsNIntegral (Algebra.adjoin (semifiltrationReesAlgebra I hI) {(Polynomial.C v : B[X])})
        B[X] n (Polynomial.C u * Polynomial.X) := by
  let S := Algebra.adjoin A {v}
  let I_S := fun ρ ↦ (I ρ).map (algebraMap A S)
  let hI_S := theorem9a I hI v
  let R := semifiltrationReesAlgebra I hI
  let R_S := semifiltrationReesAlgebra I_S hI_S
  let := reesPolyAlgebra A B I hI
  have := reesPolyAlgebra_isScalarTower A B I hI
  let T := Algebra.adjoin R {(Polynomial.C v : B[X])}
  have hmap := map_semifiltrationReesAlgebra_adjoin_eq_adjoin I hI v
  let f : R_S →+* B[X] := (Polynomial.mapRingHom S.val).comp R_S.val.toRingHom
  have hf_mem : ∀ p : R_S, f p ∈ T := by
    intro p
    have hp_in : f p ∈ (R_S.restrictScalars A).map (Polynomial.mapAlgHom S.val) :=
      ⟨(p : S[X]), p.2, rfl⟩
    rw [hmap] at hp_in
    exact hp_in
  let g : R_S →+* T := f.codRestrict T.toSubring hf_mem
  have hg_bij : Function.Bijective g := by
    refine ⟨fun p q hpq => ?_, fun t => ?_⟩
    · have hpq' : f p = f q := congrArg Subtype.val hpq
      have hmap_eq : (p : S[X]).map S.val.toRingHom = (q : S[X]).map S.val.toRingHom := hpq'
      exact Subtype.ext (Polynomial.map_injective S.val.toRingHom Subtype.val_injective hmap_eq)
    · have ht_in : (t : B[X]) ∈ (R_S.restrictScalars A).map (Polynomial.mapAlgHom S.val) := by
        rw [hmap]
        exact t.2
      obtain ⟨p, hp, hpf⟩ := ht_in
      refine ⟨⟨p, hp⟩, Subtype.ext hpf⟩
  let e : R_S ≃+* T := RingEquiv.ofBijective g hg_bij
  refine (theorem7 hI_S).trans ?_
  exact @isNIntegral_iff_of_ringEquiv_comp R_S T B[X] _ _ _
    (reesPolyAlgebra S B I_S hI_S) _ e (RingHom.ext fun _ => rfl) n (Polynomial.C u * Polynomial.X)

/-- Pushing an ideal semifiltration `I` of `A` forward along `A → A[x]`, `A → A[y]`, and
`A → A[xy]` produces ideal semifiltrations of `A[x]`, `A[y]`, and `A[xy]`. -/
theorem theorem23a {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    (I : ℕ → Ideal A) (hI : IsIdealSemifiltration I) (x y : B) :
    IsIdealSemifiltration (fun ρ ↦ (I ρ).map (algebraMap A (Algebra.adjoin A {x}))) ∧
      IsIdealSemifiltration (fun ρ ↦ (I ρ).map (algebraMap A (Algebra.adjoin A {y}))) ∧
      IsIdealSemifiltration (fun ρ ↦ (I ρ).map (algebraMap A (Algebra.adjoin A {x * y}))) :=
  ⟨theorem9a I hI x, theorem9a I hI y, theorem9a I hI (x * y)⟩

/-- If `u` is `n`-integral over `(A[x], I · A[x])` and `m`-integral over `(A[y], I · A[y])`,
then `u` is `l`-integral over `(A[xy], I · A[xy])` for some `l : ℕ`. -/
theorem theorem23b {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    {I : ℕ → Ideal A} (hI : IsIdealSemifiltration I) {x y : B} {m n : ℕ} {u : B}
    (hx : IsNIntegralOver (Algebra.adjoin A {x}) B
      (fun ρ ↦ (I ρ).map (algebraMap A (Algebra.adjoin A {x}))) n u)
    (hy : IsNIntegralOver (Algebra.adjoin A {y}) B
      (fun ρ ↦ (I ρ).map (algebraMap A (Algebra.adjoin A {y}))) m u) :
    ∃ l : ℕ, IsNIntegralOver (Algebra.adjoin A {x * y}) B
      (fun ρ ↦ (I ρ).map (algebraMap A (Algebra.adjoin A {x * y}))) l u := by
  let := reesPolyAlgebra A B I hI
  have hx' := (lem_N_b hI x u n).mp hx
  have hy' := (lem_N_b hI y u m).mp hy
  obtain ⟨l, hl⟩ := theorem22 hx' hy'
  rw [← map_mul] at hl
  exact ⟨l, (lem_N_b hI (x * y) u l).mpr hl⟩

end SemifiltrationLombardi

/-! ## Section 5.4: Second proof of Corollary 1.12 -/

section SecondProofCorollary3

/-- Second proof of `corollary3` derived directly from `lemma18` with `m = 1`, `n = 1`, `μ = β`,
`ν = α`. -/
theorem corollary3_second_proof {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    {α β : ℕ} (hpos : 0 < α + β) {u v : B} {s t : ℕ → A}
    (hs : ∑ i ∈ Finset.range (α + 1), algebraMap A B (s i) * v ^ i = u)
    (ht : ∑ i ∈ Finset.range (β + 1), algebraMap A B (t i) * v ^ (β - i) = u * v ^ β) :
    IsNIntegral A B (α + β) u := by
  have h1 : (1 : B) ∈ Submodule.span A ((u ^ ·) '' (Finset.range 1 : Set ℕ)) :=
    Submodule.subset_span ⟨0, by simp, pow_zero u⟩
  have hu_span : u ∈ Submodule.span A ((v ^ ·) '' (Finset.range (α + 1) : Set ℕ)) := by
    rw [← hs]
    refine Submodule.sum_mem _ fun i hi => ?_
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  have huv_span :
      u * v ^ β ∈ Submodule.span A ((v ^ ·) '' (Finset.range (β + 1) : Set ℕ)) := by
    rw [← ht]
    refine Submodule.sum_mem _ fun i hi => ?_
    rw [← Algebra.smul_def]
    have hi' : β - i < β + 1 := by
      simp only [Finset.mem_range] at hi
      omega
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨β - i, by simp [hi'], rfl⟩)
  have hu₁ : u ^ 1 ∈ Submodule.span A ((u ^ ·) '' (Finset.range 1 : Set ℕ)) *
      Submodule.span A ((v ^ ·) '' (Finset.range (α + 1) : Set ℕ)) := by
    have hmul := Submodule.mul_mem_mul h1 hu_span
    simpa using hmul
  have hux : u ^ 1 * v ^ β ∈
      Submodule.span A ((u ^ ·) '' (Finset.range 1 : Set ℕ)) *
          Submodule.span A ((v ^ ·) '' (Finset.range (β + 1) : Set ℕ)) +
        Submodule.span A ((u ^ ·) '' (Finset.range (1 + 1) : Set ℕ)) *
          Submodule.span A ((v ^ ·) '' (Finset.range β : Set ℕ)) := by
    have hmul := Submodule.mul_mem_mul h1 huv_span
    rw [one_mul] at hmul
    rw [pow_one]
    exact Submodule.mem_sup_left hmul
  have hlem := lemma18 (m := 1) (n := 1) (μ := β) (ν := α) (by omega) hu₁ hux
  simpa [add_comm] using hlem

end SecondProofCorollary3

/-! ## Non-vacuity benchmarks -/

section Benchmarks

/-- Concrete non-vacuity benchmark for `theorem21`: in `ℤ√2`, `√2` is `1`-integral over
`ℤ[1 + √2]` and over `ℤ[√2 - 1]`, whose generators multiply to `1 ∈ ℤ`, so `√2` is `l`-integral
over `ℤ` for some `l`. -/
theorem theorem21_sqrtd_two_benchmark :
    ∃ l : ℕ, IsNIntegral ℤ (ℤ√2) l Zsqrtd.sqrtd := by
  let x : ℤ√2 := 1 + Zsqrtd.sqrtd
  let y : ℤ√2 := Zsqrtd.sqrtd - 1
  have hxy : x * y ∈ Set.range (algebraMap ℤ (ℤ√2)) := by
    refine ⟨1, ?_⟩
    ext <;> simp [x, y]
  have hx : IsNIntegral (Algebra.adjoin ℤ {x}) (ℤ√2) 1 Zsqrtd.sqrtd := by
    let S := Algebra.adjoin ℤ {x}
    have hmem : Zsqrtd.sqrtd ∈ S := by
      have hx_mem : x ∈ S := Algebra.subset_adjoin rfl
      have h1_mem : (1 : ℤ√2) ∈ S := S.one_mem
      have hsub : x - 1 = Zsqrtd.sqrtd := by ring
      rw [← hsub]
      exact S.sub_mem hx_mem h1_mem
    refine ⟨X - C ⟨Zsqrtd.sqrtd, hmem⟩, ⟨?_, ?_⟩, ?_⟩
    · exact (natDegree_sub_le _ _).trans (max_le natDegree_X_le (by simp))
    · simp
    · simp
  have hy : IsNIntegral (Algebra.adjoin ℤ {y}) (ℤ√2) 1 Zsqrtd.sqrtd := by
    let S := Algebra.adjoin ℤ {y}
    have hmem : Zsqrtd.sqrtd ∈ S := by
      have hy_mem : y ∈ S := Algebra.subset_adjoin rfl
      have h1_mem : (1 : ℤ√2) ∈ S := S.one_mem
      have hadd : y + 1 = Zsqrtd.sqrtd := by ring
      rw [← hadd]
      exact S.add_mem hy_mem h1_mem
    refine ⟨X - C ⟨Zsqrtd.sqrtd, hmem⟩, ⟨?_, ?_⟩, ?_⟩
    · exact (natDegree_sub_le _ _).trans (max_le natDegree_X_le (by simp))
    · simp
    · simp
  exact theorem21 hxy hx hy

/-- Concrete non-vacuity benchmark for `theorem22`: in `ℚ`, `1 / 2` (which is not integral over
`ℤ`) is `1`-integral over `ℤ[1 / 6]` and over `ℤ[1 / 10]`, hence `l`-integral over
`ℤ[(1 / 6) * (1 / 10)]` for some `l`. -/
theorem theorem22_rat_benchmark :
    ∃ l : ℕ, IsNIntegral (Algebra.adjoin ℤ {((1 / 6 : ℚ) * (1 / 10 : ℚ))}) ℚ l (1 / 2 : ℚ) := by
  have hx : IsNIntegral (Algebra.adjoin ℤ {(1 / 6 : ℚ)}) ℚ 1 (1 / 2 : ℚ) := by
    let S := Algebra.adjoin ℤ {(1 / 6 : ℚ)}
    have hmem : (1 / 2 : ℚ) ∈ S := by
      have h3 : (algebraMap ℤ ℚ 3) * (1 / 6 : ℚ) = (1 / 2 : ℚ) := by norm_num
      rw [← h3]
      exact S.mul_mem (S.algebraMap_mem 3) (Algebra.subset_adjoin rfl)
    refine ⟨X - C ⟨1 / 2, hmem⟩, ⟨?_, ?_⟩, ?_⟩
    · exact (natDegree_sub_le _ _).trans (max_le natDegree_X_le (by simp))
    · simp
    · simp
  have hy : IsNIntegral (Algebra.adjoin ℤ {(1 / 10 : ℚ)}) ℚ 1 (1 / 2 : ℚ) := by
    let S := Algebra.adjoin ℤ {(1 / 10 : ℚ)}
    have hmem : (1 / 2 : ℚ) ∈ S := by
      have h5 : (algebraMap ℤ ℚ 5) * (1 / 10 : ℚ) = (1 / 2 : ℚ) := by norm_num
      rw [← h5]
      exact S.mul_mem (S.algebraMap_mem 5) (Algebra.subset_adjoin rfl)
    refine ⟨X - C ⟨1 / 2, hmem⟩, ⟨?_, ?_⟩, ?_⟩
    · exact (natDegree_sub_le _ _).trans (max_le natDegree_X_le (by simp))
    · simp
    · simp
  exact theorem22 hx hy

/-- Concrete non-vacuity benchmark for `theorem23b`: over `(ℤ, (2ℤ)^ρ)`, `1 : ℚ` is `1`-integral
over `(ℤ[1 / 6], (2ℤ)^ρ · ℤ[1 / 6])` and over `(ℤ[1 / 10], (2ℤ)^ρ · ℤ[1 / 10])`, hence
`l`-integral over `(ℤ[(1 / 6) * (1 / 10)], (2ℤ)^ρ · ℤ[(1 / 6) * (1 / 10)])` for some `l`. -/
theorem theorem23b_rat_benchmark :
    ∃ l : ℕ, IsNIntegralOver (Algebra.adjoin ℤ {((1 / 6 : ℚ) * (1 / 10 : ℚ))}) ℚ
      (fun ρ ↦ ((Ideal.span {(2 : ℤ)}) ^ ρ).map
        (algebraMap ℤ (Algebra.adjoin ℤ {((1 / 6 : ℚ) * (1 / 10 : ℚ))}))) l (1 : ℚ) := by
  let I : ℕ → Ideal ℤ := fun ρ ↦ (Ideal.span {(2 : ℤ)}) ^ ρ
  have hI : IsIdealSemifiltration I := isIdealSemifiltration_pow (Ideal.span {(2 : ℤ)})
  have h2 : (2 : ℤ) ∈ I 1 := by
    dsimp only [I]
    rw [pow_one]
    exact Ideal.subset_span rfl
  have hx : IsNIntegralOver (Algebra.adjoin ℤ {(1 / 6 : ℚ)}) ℚ
      (fun ρ ↦ (I ρ).map (algebraMap ℤ (Algebra.adjoin ℤ {(1 / 6 : ℚ)}))) 1 (1 : ℚ) := by
    let S := Algebra.adjoin ℤ {(1 / 6 : ℚ)}
    have h1_eq :
        (1 : S) = algebraMap ℤ S 2 * (algebraMap ℤ S 3 * ⟨1 / 6, Algebra.subset_adjoin rfl⟩) := by
      apply Subtype.ext
      change (1 : ℚ) = algebraMap ℤ ℚ 2 * (algebraMap ℤ ℚ 3 * (1 / 6 : ℚ))
      norm_num
    have h1_mem : (1 : S) ∈ (I 1).map (algebraMap ℤ S) := by
      rw [h1_eq]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ h2)
    have h := (theorem8a (B := ℚ) (theorem9a I hI (1 / 6 : ℚ)) (1 : S)).mpr ⟨1, h1_mem, by simp⟩
    simpa using h
  have hy : IsNIntegralOver (Algebra.adjoin ℤ {(1 / 10 : ℚ)}) ℚ
      (fun ρ ↦ (I ρ).map (algebraMap ℤ (Algebra.adjoin ℤ {(1 / 10 : ℚ)}))) 1 (1 : ℚ) := by
    let S := Algebra.adjoin ℤ {(1 / 10 : ℚ)}
    have h1_eq :
        (1 : S) = algebraMap ℤ S 2 * (algebraMap ℤ S 5 * ⟨1 / 10, Algebra.subset_adjoin rfl⟩) := by
      apply Subtype.ext
      change (1 : ℚ) = algebraMap ℤ ℚ 2 * (algebraMap ℤ ℚ 5 * (1 / 10 : ℚ))
      norm_num
    have h1_mem : (1 : S) ∈ (I 1).map (algebraMap ℤ S) := by
      rw [h1_eq]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ h2)
    have h := (theorem8a (B := ℚ) (theorem9a I hI (1 / 10 : ℚ)) (1 : S)).mpr ⟨1, h1_mem, by simp⟩
    simpa using h
  exact theorem23b hI hx hy

end Benchmarks

end Papers.arxiv_1907_06125

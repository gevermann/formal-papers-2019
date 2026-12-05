module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Grossack, "Extensions of Abelian
   Automata Groups", arXiv:1903.06997, https://arxiv.org/abs/1903.06997. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.AdjoinRoot

import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Half-Integral Companion Matrices and the Cyclic Module `ℤ[x] / (χ*)`

This module formalizes the `1/2`-integral companion matrices `A` in rational canonical form from
Section 1.2 (`main.tex:371-398`) and the cyclic `ℤ[x] / (χ*)`-module structure from Section 2
(`main.tex:645-655`) of Chris Grossack, *Extensions of Abelian Automata Groups*
(`arXiv:1903.06997`).

## Main definitions

* `Papers.arxiv_1903_06997.stdBasisOne`: the standard basis vector `e₁ = (1, 0, …, 0) ∈ ℤ^m`.
* `Papers.arxiv_1903_06997.HalfIntCompanion`: a `1/2`-integral `m × m` companion matrix `A`
  with `ℚ`-irreducible characteristic polynomial `χ(x) = x^m + (1/2) g(x)` and `g(0) = ±1`.
* `Papers.arxiv_1903_06997.HalfIntCompanion.toMatrix` and
  `Papers.arxiv_1903_06997.HalfIntCompanion.invMatrix`: the matrices `A ∈ M_m(ℚ)` and
  `A⁻¹ ∈ M_m(ℤ)`.
* `Papers.arxiv_1903_06997.HalfIntCompanion.QuotRing`: the quotient ring `ℤ[x] / (χ*)`
  (`AdjoinRoot A.invCharPoly`), identified with `ℤ^m` via `vecEquivQuot`.
* `Papers.arxiv_1903_06997.HalfIntCompanion.ev0Mod2`: the ring homomorphism
  `ℤ[x] / (χ*) →+* ZMod 2` recording parity of the constant term.
* `Papers.arxiv_1903_06997.HalfIntCompanion.halfMul`: integral action of `A` on
  `2ℤ ⊕ ℤ^{m-1}`.

## Main results

* `Papers.arxiv_1903_06997.HalfIntCompanion.toMatrix_charpoly` and
  `Papers.arxiv_1903_06997.HalfIntCompanion.invMatrix_charpoly`: exact characteristic
  polynomials `χ` and `χ*`.
* `Papers.arxiv_1903_06997.HalfIntCompanion.vecEquivQuot_invMatrix_mulVec`: `A⁻¹` corresponds
  to multiplication by `x` in `ℤ[x] / (χ*)`.
* `Papers.arxiv_1903_06997.HalfIntCompanion.halfMul_qmul`: `A` commutes with the
  `ℤ[x] / (χ*)`-action on even vectors.
* `Papers.arxiv_1903_06997.HalfIntCompanion.eq_zero_of_forall_quotX_pow_dvd`: no nonzero
  element of `ℤ[x] / (χ*)` is infinitely divisible by `x`.
-/

public section

namespace Papers.arxiv_1903_06997

open Polynomial

/-- Standard first basis vector `e₁ = (1, 0, …, 0) ∈ ℤ^m`. -/
@[expose] def stdBasisOne (m : ℕ) [NeZero m] : Fin m → ℤ :=
  Pi.single (0 : Fin m) 1

@[simp] theorem stdBasisOne_zero (m : ℕ) [NeZero m] : stdBasisOne m 0 = 1 := by
  simp [stdBasisOne]

@[simp] theorem stdBasisOne_apply_of_ne {m : ℕ} [NeZero m] {i : Fin m} (hi : i ≠ 0) :
    stdBasisOne m i = 0 := by
  simp [stdBasisOne, hi]

theorem stdBasisOne_odd (m : ℕ) [NeZero m] : Odd (stdBasisOne m 0) := by
  rw [stdBasisOne_zero]
  exact ⟨0, by ring⟩

/-- The characteristic polynomial `χ(x) = x^m + (1/2) g(x) ∈ ℚ[X]` associated to `g : Fin m → ℤ`
(`main.tex:388-389`). -/
@[expose] noncomputable def chiPoly {m : ℕ} (g : Fin m → ℤ) : ℚ[X] :=
  X ^ m + C (1 / 2 : ℚ) * ∑ k : Fin m, C (g k : ℚ) * X ^ (k : ℕ)

theorem chiPoly_eq {m : ℕ} (g : Fin m → ℤ) :
    chiPoly g = X ^ m + C (1 / 2 : ℚ) * ∑ k : Fin m, C (g k : ℚ) * X ^ (k : ℕ) := by
  rfl

/-- A `1/2`-integral `m × m` matrix `A` in rational canonical form (`main.tex:371-391`),
specified by the integer polynomial coefficients `g : Fin m → ℤ` of `χ(x) = x^m + (1/2) g(x)` with
`g(0) = ±1` and `χ` irreducible over `ℚ`. -/
@[ext]
structure HalfIntCompanion (m : ℕ) [NeZero m] where
  /-- Coefficients `g_0, …, g_{m-1}` of `g(x) = ∑ g_k x^k ∈ ℤ[X]`. -/
  g : Fin m → ℤ
  /-- Constant term satisfies `g_0 = ±1`. -/
  g0_sq : g 0 * g 0 = 1
  /-- Characteristic polynomial `χ(x) = x^m + (1/2) g(x)` is irreducible over `ℚ`. -/
  irreducible_chi : Irreducible (chiPoly g)

namespace HalfIntCompanion

variable {m : ℕ} [NeZero m] (A : HalfIntCompanion m)

theorem m_pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)

/-- The characteristic polynomial `χ ∈ ℚ[X]` of `A`. -/
@[expose] noncomputable def chi : ℚ[X] :=
  chiPoly A.g

theorem g0_eq_one_or_neg_one : A.g 0 = 1 ∨ A.g 0 = -1 := by
  have h : (A.g 0 - 1) * (A.g 0 + 1) = 0 := by
    have := A.g0_sq
    linarith
  rcases mul_eq_zero.mp h with h1 | h2
  · left; linarith
  · right; linarith

theorem g0_ne_zero : A.g 0 ≠ 0 := by
  intro h
  have := A.g0_sq
  rw [h] at this
  omega

/-- The `1/2`-integral companion matrix `A ∈ M_m(ℚ)` with the negated coefficients of `χ` in its
first column and `1`s on the superdiagonal (`main.tex:377-391`, `main.tex:619`). -/
def toMatrix : Matrix (Fin m) (Fin m) ℚ :=
  Matrix.of fun i j ↦
    if j.1 = 0 then -(A.g ⟨m - 1 - i.1, by omega⟩ : ℚ) / 2
    else if i.1 + 1 = j.1 then 1
    else 0

theorem toMatrix_apply (i j : Fin m) :
    A.toMatrix i j =
      if j.1 = 0 then -(A.g ⟨m - 1 - i.1, by omega⟩ : ℚ) / 2
      else if i.1 + 1 = j.1 then 1
      else 0 := by
  rfl

/-- The integral inverse matrix `A⁻¹ ∈ M_m(ℤ)` (`main.tex:645-647`). -/
def invMatrix : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun i j ↦
    if i.1 = j.1 + 1 then 1
    else if j.1 = m - 1 then
      if h : i.1 = 0 then -2 * A.g 0
      else -A.g 0 * A.g ⟨m - i.1, by omega⟩
    else 0

theorem invMatrix_apply (i j : Fin m) :
    A.invMatrix i j =
      if i.1 = j.1 + 1 then 1
      else if j.1 = m - 1 then
        if h : i.1 = 0 then -2 * A.g 0
        else -A.g 0 * A.g ⟨m - i.1, by omega⟩
      else 0 := by
  rfl

theorem toMatrix_mul_invMatrix :
    A.toMatrix * A.invMatrix.map (Int.castRingHom ℚ) = 1 := by
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hk : k.1 = m - 1
  · have hsum :
        ∑ j : Fin m, A.toMatrix i j * (A.invMatrix.map (Int.castRingHom ℚ)) j k =
          A.toMatrix i 0 * (A.invMatrix.map (Int.castRingHom ℚ)) 0 k +
          if h : i.1 + 1 < m then
            A.toMatrix i ⟨i.1 + 1, h⟩ *
              (A.invMatrix.map (Int.castRingHom ℚ)) ⟨i.1 + 1, h⟩ k
          else 0 := by
      have h0 : ∀ j : Fin m, j ≠ 0 → j.1 ≠ i.1 + 1 →
          A.toMatrix i j * (A.invMatrix.map (Int.castRingHom ℚ)) j k = 0 := by
        intro j hj0 hji
        have htm : A.toMatrix i j = 0 := by
          simp [toMatrix, hj0, Ne.symm hji]
        rw [htm, zero_mul]
      by_cases hi : i.1 + 1 < m
      · rw [dite_eq_left hi]
        let j₁ : Fin m := ⟨i.1 + 1, hi⟩
        have hne : (0 : Fin m) ≠ j₁ := fun h ↦ by
          have := congrArg Fin.val h
          simp [j₁] at this
        rw [Finset.sum_eq_add (a := 0) (b := j₁) hne]
        · intro j _ hj
          exact h0 j hj.1 (fun h ↦ hj.2 (Fin.ext h))
        · simp
        · simp
      · rw [dite_eq_right hi, add_zero]
        rw [Finset.sum_eq_single (0 : Fin m)]
        · intro j _ hj0
          exact h0 j hj0 (by omega)
        · simp
    rw [hsum]
    have h0term : A.toMatrix i 0 * (A.invMatrix.map (Int.castRingHom ℚ)) 0 k =
        (A.g 0 : ℚ) * (A.g ⟨m - 1 - i.1, by omega⟩ : ℚ) := by
      have h0ne : ¬ (0 : ℕ) = m - 1 + 1 := by omega
      simp only [toMatrix, invMatrix, Matrix.of_apply, Matrix.map_apply, eq_intCast, Fin.val_zero,
        ↓reduceIte, ↓reduceDIte, hk, h0ne]
      push_cast
      ring
    rw [h0term]
    by_cases hi : i.1 + 1 < m
    · rw [dite_eq_left hi]
      have hik : i ≠ k := fun h ↦ by
        have := congrArg Fin.val h
        omega
      rw [ite_eq_right hik]
      have h1term : A.toMatrix i ⟨i.1 + 1, hi⟩ *
          (A.invMatrix.map (Int.castRingHom ℚ)) ⟨i.1 + 1, hi⟩ k =
          -(A.g 0 : ℚ) * (A.g ⟨m - 1 - i.1, by omega⟩ : ℚ) := by
        have h1ne0 : i.1 + 1 ≠ 0 := by omega
        have h1nek : ¬ i.1 + 1 = m - 1 + 1 := by omega
        simp only [toMatrix, invMatrix, Matrix.of_apply, Matrix.map_apply, eq_intCast, hk,
          h1ne0, h1nek, ↓reduceIte, ↓reduceDIte]
        have hidx : (⟨m - (i.1 + 1), by omega⟩ : Fin m) = ⟨m - 1 - i.1, by omega⟩ := by
          ext; dsimp only; omega
        rw [hidx]
        push_cast
        ring
      rw [h1term]
      ring
    · rw [dite_eq_right hi, add_zero]
      have hik : i = k := Fin.ext (by omega)
      rw [ite_eq_left hik]
      have hidx : (⟨m - 1 - i.1, by omega⟩ : Fin m) = 0 := by
        ext
        simp only [Fin.val_zero]
        omega
      rw [hidx]
      have hsq : (A.g 0 : ℚ) * (A.g 0 : ℚ) = 1 := by exact_mod_cast A.g0_sq
      exact hsq
  · have hklt : k.1 + 1 < m := by omega
    let j₁ : Fin m := ⟨k.1 + 1, hklt⟩
    rw [Finset.sum_eq_single j₁]
    · have hj1ne0 : j₁.1 ≠ 0 := by simp [j₁]
      simp only [toMatrix, invMatrix, Matrix.of_apply, Matrix.map_apply, eq_intCast, j₁,
        hj1ne0, ↓reduceIte, Int.cast_one, mul_one]
      by_cases hik : i = k
      · subst hik; simp
      · have hne : i.1 ≠ k.1 := Fin.val_ne_of_ne hik
        simp [hik, hne]
    · intro j _ hne
      have hjne : j.1 ≠ k.1 + 1 := fun h ↦ hne (Fin.ext h)
      have him : A.invMatrix j k = 0 := by simp [invMatrix, hjne, hk]
      simp [him]
    · simp

theorem invMatrix_mul_toMatrix :
    A.invMatrix.map (Int.castRingHom ℚ) * A.toMatrix = 1 :=
  (Matrix.mul_eq_one_comm_of_card_eq (m := Fin m) (n := Fin m) (R := ℚ)
    (A := A.toMatrix) (B := A.invMatrix.map (Int.castRingHom ℚ)) rfl).mp
    A.toMatrix_mul_invMatrix

/-- The characteristic polynomial `χ* ∈ ℤ[X]` of `A⁻¹` (`main.tex:652-653`). -/
@[expose] noncomputable def invCharPoly : ℤ[X] :=
  X ^ m + C (2 * A.g 0) +
    ∑ k : Fin m, if h : k.1 = 0 then 0 else C (A.g 0 * A.g ⟨m - k.1, by omega⟩) * X ^ (k : ℕ)

theorem invCharPoly_coeff (n : ℕ) :
    A.invCharPoly.coeff n =
      if n = m then 1
      else if n = 0 then 2 * A.g 0
      else if h : 1 ≤ n ∧ n < m then A.g 0 * A.g ⟨m - n, by omega⟩
      else 0 := by
  unfold invCharPoly
  rw [coeff_add, coeff_add, coeff_X_pow, coeff_C, Polynomial.finsetSum_coeff]
  have hsum :
      (∑ k : Fin m,
          (if h : k.1 = 0 then (0 : ℤ[X])
            else C (A.g 0 * A.g ⟨m - k.1, by omega⟩) * X ^ (k : ℕ)).coeff n) =
        if h : 1 ≤ n ∧ n < m then A.g 0 * A.g ⟨m - n, by omega⟩ else 0 := by
    by_cases hn : 1 ≤ n ∧ n < m
    · rw [dite_eq_left hn, Finset.sum_eq_single (⟨n, hn.2⟩ : Fin m)]
      · have hn0 : n ≠ 0 := by omega
        rw [dite_eq_right hn0, coeff_C_mul_X_pow, ite_eq_left rfl]
      · intro k _ hkn
        by_cases hk0 : k.1 = 0
        · simp [hk0]
        · have hk' : n ≠ (k : ℕ) := fun h ↦ hkn (Fin.ext h.symm)
          rw [dite_eq_right hk0, coeff_C_mul_X_pow, ite_eq_right hk']
      · simp
    · rw [dite_eq_right hn]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk0 : k.1 = 0
      · simp [hk0]
      · have hkn : n ≠ (k : ℕ) := by omega
        rw [dite_eq_right hk0, coeff_C_mul_X_pow, ite_eq_right hkn]
  rw [hsum]
  have hm := m_pos (m := m)
  by_cases hnm : n = m
  · rw [hnm]
    have h0 : ¬ m = 0 := by omega
    simp [h0]
  · rw [ite_eq_right hnm, ite_eq_right hnm, zero_add]
    by_cases hn0 : n = 0
    · rw [hn0]
      simp
    · simp [hn0]

theorem invCharPoly_coeff_zero : A.invCharPoly.coeff 0 = 2 * A.g 0 := by
  have hm := m_pos (m := m)
  rw [A.invCharPoly_coeff 0]
  have h0m : (0 : ℕ) ≠ m := by omega
  simp [h0m]

theorem invCharPoly_natDegree : A.invCharPoly.natDegree = m := by
  apply le_antisymm
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
    rw [A.invCharPoly_coeff n]
    have h1 : n ≠ m := by omega
    have h2 : n ≠ 0 := by omega
    have h3 : ¬ (1 ≤ n ∧ n < m) := by omega
    simp [h1, h2, h3]
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [A.invCharPoly_coeff m]
    simp

theorem invCharPoly_monic : A.invCharPoly.Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, A.invCharPoly_natDegree,
    A.invCharPoly_coeff m]
  simp

theorem chi_coeff (n : ℕ) :
    A.chi.coeff n =
      if n = m then 1
      else if h : n < m then (A.g ⟨n, h⟩ : ℚ) / 2
      else 0 := by
  unfold chi chiPoly
  rw [coeff_add, coeff_X_pow, coeff_C_mul, Polynomial.finsetSum_coeff]
  have hsum :
      (∑ k : Fin m, (C (A.g k : ℚ) * X ^ (k : ℕ)).coeff n) =
        if h : n < m then (A.g ⟨n, h⟩ : ℚ) else 0 := by
    by_cases hn : n < m
    · rw [dite_eq_left hn, Finset.sum_eq_single (⟨n, hn⟩ : Fin m)]
      · rw [coeff_C_mul_X_pow, ite_eq_left rfl]
      · intro k _ hkn
        have hk' : n ≠ (k : ℕ) := fun h ↦ hkn (Fin.ext h.symm)
        rw [coeff_C_mul_X_pow, ite_eq_right hk']
      · simp
    · rw [dite_eq_right hn]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk' : n ≠ (k : ℕ) := by omega
      rw [coeff_C_mul_X_pow, ite_eq_right hk']
  rw [hsum]
  by_cases hnm : n = m
  · rw [hnm]
    simp
  · rw [ite_eq_right hnm, ite_eq_right hnm, zero_add]
    by_cases hn : n < m
    · rw [dite_eq_left hn, dite_eq_left hn]; ring
    · rw [dite_eq_right hn, dite_eq_right hn, mul_zero]

theorem chi_natDegree : A.chi.natDegree = m := by
  apply le_antisymm
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
    rw [A.chi_coeff n]
    have h1 : n ≠ m := by omega
    have h2 : ¬ n < m := by omega
    simp [h1, h2]
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [A.chi_coeff m]
    simp

theorem chi_monic : A.chi.Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, A.chi_natDegree, A.chi_coeff m]
  simp

theorem chi_coeff_zero : A.chi.coeff 0 = (A.g 0 : ℚ) / 2 := by
  have hm := m_pos (m := m)
  rw [A.chi_coeff 0]
  have h0m : (0 : ℕ) ≠ m := by omega
  simp [h0m, hm]

theorem invCharPoly_map_eq_reverse :
    A.invCharPoly.map (Int.castRingHom ℚ) = C (2 * (A.g 0 : ℚ)) * A.chi.reverse := by
  have hm := m_pos (m := m)
  have hsq : (A.g 0 : ℚ) * (A.g 0 : ℚ) = 1 := by exact_mod_cast A.g0_sq
  ext n
  rw [coeff_map, eq_intCast, A.invCharPoly_coeff n, coeff_C_mul, coeff_reverse, A.chi_natDegree]
  by_cases hnm : n = m
  · rw [hnm, ite_eq_left rfl, revAt_le (le_refl m), Nat.sub_self, A.chi_coeff_zero]
    push_cast
    linear_combination -hsq
  · rw [ite_eq_right hnm]
    by_cases hn0 : n = 0
    · rw [hn0, ite_eq_left rfl, revAt_zero, A.chi_coeff m, ite_eq_left rfl]
      push_cast
      ring
    · rw [ite_eq_right hn0]
      by_cases hlt : n < m
      · have h1 : 1 ≤ n ∧ n < m := ⟨by omega, hlt⟩
        have hsub_ne : m - n ≠ m := by omega
        have hsub_lt : m - n < m := by omega
        rw [dite_eq_left h1, revAt_le (le_of_lt hlt), A.chi_coeff (m - n),
          ite_eq_right hsub_ne, dite_eq_left hsub_lt]
        push_cast
        ring
      · have h1 : ¬ (1 ≤ n ∧ n < m) := by omega
        rw [dite_eq_right h1, revAt_eq_self_of_lt (by omega), A.chi_coeff n,
          ite_eq_right hnm, dite_eq_right hlt, mul_zero]
        simp

private theorem reverse_reverse_of_coeff_zero_ne_zero {K : Type*} [Field K] {f : K[X]}
    (h0 : f.coeff 0 ≠ 0) : f.reverse.reverse = f := by
  have htd : f.natTrailingDegree = 0 := Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr h0)
  have hdeg : f.reverse.natDegree = f.natDegree := by
    rw [Polynomial.reverse_natDegree, htd, Nat.sub_zero]
  ext n
  rw [coeff_reverse, hdeg, coeff_reverse, revAt_invol]

private theorem irreducible_reverse_of_coeff_zero_ne_zero {K : Type*} [Field K] {f : K[X]}
    (hf : Irreducible f) (h0 : f.coeff 0 ≠ 0) : Irreducible f.reverse := by
  have htd : f.natTrailingDegree = 0 := Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr h0)
  have hdeg : f.reverse.natDegree = f.natDegree := by
    rw [Polynomial.reverse_natDegree, htd, Nat.sub_zero]
  have h0rev : f.reverse.coeff 0 ≠ 0 := by
    rw [coeff_zero_reverse]
    exact Polynomial.leadingCoeff_ne_zero.mpr hf.ne_zero
  refine ⟨?_, ?_⟩
  · intro hu
    have hdeg0 : f.reverse.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [hdeg] at hdeg0
    have huf : IsUnit f := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
      exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr h0)
    exact hf.not_isUnit huf
  · intro a b hab
    have ha0 : a.coeff 0 ≠ 0 := by
      intro h
      have hmul : (a * b).coeff 0 = 0 := by simp [Polynomial.mul_coeff_zero, h]
      rw [← hab] at hmul
      exact h0rev hmul
    have hb0 : b.coeff 0 ≠ 0 := by
      intro h
      have hmul : (a * b).coeff 0 = 0 := by simp [Polynomial.mul_coeff_zero, h]
      rw [← hab] at hmul
      exact h0rev hmul
    have hrev : f = a.reverse * b.reverse := by
      rw [← reverse_reverse_of_coeff_zero_ne_zero h0, hab, Polynomial.reverse_mul_of_domain]
    rcases hf.isUnit_or_isUnit hrev with hua | hub
    · left
      have hda : a.reverse.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hua
      have htda : a.natTrailingDegree = 0 := Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr ha0)
      rw [Polynomial.reverse_natDegree, htda, Nat.sub_zero] at hda
      rw [Polynomial.eq_C_of_natDegree_eq_zero hda]
      exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr ha0)
    · right
      have hdb : b.reverse.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hub
      have htdb : b.natTrailingDegree = 0 := Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hb0)
      rw [Polynomial.reverse_natDegree, htdb, Nat.sub_zero] at hdb
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdb]
      exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hb0)

/-- `χ*` is irreducible over `ℚ` (`main.tex:649`). -/
theorem invCharPoly_irreducible_rat :
    Irreducible (A.invCharPoly.map (Int.castRingHom ℚ)) := by
  rw [A.invCharPoly_map_eq_reverse]
  have h0 : A.chi.coeff 0 ≠ 0 := by
    rw [A.chi_coeff_zero]
    have hg0 : (A.g 0 : ℚ) ≠ 0 := by exact_mod_cast A.g0_ne_zero
    exact div_ne_zero hg0 two_ne_zero
  have hunit : IsUnit (C (2 * (A.g 0 : ℚ))) := by
    refine Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr ?_)
    have hg0 : (A.g 0 : ℚ) ≠ 0 := by exact_mod_cast A.g0_ne_zero
    exact mul_ne_zero two_ne_zero hg0
  exact (Associated.irreducible_iff ⟨hunit.unit, mul_comm _ _⟩).mp
    (irreducible_reverse_of_coeff_zero_ne_zero A.irreducible_chi h0)

/-- `χ*` is irreducible (and prime) in `ℤ[X]`. -/
theorem invCharPoly_prime : Prime A.invCharPoly := by
  have hirr : Irreducible A.invCharPoly :=
    (A.invCharPoly_monic.isPrimitive.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mpr
      A.invCharPoly_irreducible_rat
  exact UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr

/-- `A⁻¹` shifts standard basis vectors `e_k ↦ e_{k+1}` for `k + 1 < m`. -/
theorem invMatrix_mulVec_single_lt {k : ℕ} (hk : k + 1 < m) :
    A.invMatrix.mulVec (Pi.single (⟨k, by omega⟩ : Fin m) 1) =
      Pi.single (⟨k + 1, hk⟩ : Fin m) 1 := by
  ext i
  rw [Matrix.mulVec_single_one]
  simp only [Matrix.col_apply, invMatrix, Matrix.of_apply, Pi.single_apply]
  have hne : k ≠ m - 1 := by omega
  by_cases hi : i = ⟨k + 1, hk⟩
  · subst hi; simp
  · have hi' : i.1 ≠ k + 1 := fun h ↦ hi (Fin.ext h)
    simp [hi, hi', hne]

/-- Powers of `A⁻¹` applied to `e₁` yield the standard basis vectors `e_k` (`main.tex:650-655`). -/
theorem invMatrix_pow_mulVec_e1 (k : ℕ) (hk : k < m) :
    (A.invMatrix ^ k).mulVec (stdBasisOne m) = Pi.single (⟨k, hk⟩ : Fin m) 1 := by
  induction k with
  | zero =>
    rw [pow_zero, Matrix.one_mulVec]
    rfl
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih (by omega)]
    exact A.invMatrix_mulVec_single_lt hk

theorem invMatrix_mulVec_last :
    A.invMatrix.mulVec (Pi.single (⟨m - 1, Nat.sub_lt (m_pos (m := m)) one_pos⟩ : Fin m) 1) =
      -(2 * A.g 0) • Pi.single (0 : Fin m) 1 -
        ∑ k : Fin m, if h : k.1 = 0 then 0
          else (A.g 0 * A.g ⟨m - k.1, by omega⟩) • Pi.single k 1 := by
  have hm := m_pos (m := m)
  ext i
  rw [Matrix.mulVec_single_one]
  have hne : ¬ i.1 = m - 1 + 1 := by omega
  simp only [Matrix.col_apply, invMatrix, Matrix.of_apply, Pi.sub_apply, Pi.smul_apply,
    Pi.single_apply, Finset.sum_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, hne, ↓reduceIte]
  by_cases hi0 : i.1 = 0
  · have hi : i = 0 := Fin.ext hi0
    subst hi
    have hsum0 : (∑ k : Fin m,
        (if h : k.1 = 0 then (0 : Fin m → ℤ)
          else (A.g 0 * A.g ⟨m - k.1, by omega⟩) • Pi.single k 1) 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk0 : k.1 = 0
      · simp [hk0]
      · have hkne : (0 : Fin m) ≠ k := fun h ↦ hk0 (congrArg Fin.val h.symm)
        simp [hk0, hkne]
    rw [hsum0]
    simp
  · have hi_ne : i ≠ 0 := fun h ↦ hi0 (congrArg Fin.val h)
    have hsum : (∑ k : Fin m,
        (if h : k.1 = 0 then (0 : Fin m → ℤ)
          else (A.g 0 * A.g ⟨m - k.1, by omega⟩) • Pi.single k 1) i) =
        A.g 0 * A.g ⟨m - i.1, by omega⟩ := by
      rw [Finset.sum_eq_single i]
      · simp [hi0]
      · intro k _ hki
        by_cases hk0 : k.1 = 0
        · simp [hk0]
        · simp [hk0, Ne.symm hki]
      · simp
    rw [dite_eq_right hi0, ite_eq_right hi_ne, hsum]
    ring

/-- `χ*(A⁻¹) = 0`. -/
theorem aeval_invCharPoly_invMatrix :
    Polynomial.aeval A.invMatrix A.invCharPoly = 0 := by
  have hm := m_pos (m := m)
  have he1 : (Polynomial.aeval A.invMatrix A.invCharPoly).mulVec (stdBasisOne m) = 0 := by
    unfold invCharPoly
    simp only [map_add, map_pow, aeval_X, aeval_C, map_sum,
      Algebra.algebraMap_eq_smul_one, Matrix.add_mulVec, Matrix.sum_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec]
    have hpowm : (A.invMatrix ^ m).mulVec (stdBasisOne m) =
        A.invMatrix.mulVec (Pi.single (⟨m - 1, Nat.sub_lt hm one_pos⟩ : Fin m) 1) := by
      have hpowm_eq : A.invMatrix ^ m = A.invMatrix * A.invMatrix ^ (m - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hm]
      rw [hpowm_eq, ← Matrix.mulVec_mulVec,
        A.invMatrix_pow_mulVec_e1 (m - 1) (Nat.sub_lt hm one_pos)]
    rw [hpowm, A.invMatrix_mulVec_last]
    have hsum :
        (∑ k : Fin m,
            (Polynomial.aeval A.invMatrix
              (if h : k.1 = 0 then (0 : ℤ[X])
                else C (A.g 0 * A.g ⟨m - k.1, by omega⟩) * X ^ (k : ℕ))).mulVec (stdBasisOne m)) =
          ∑ k : Fin m, if h : k.1 = 0 then (0 : Fin m → ℤ)
            else (A.g 0 * A.g ⟨m - k.1, by omega⟩) • Pi.single k 1 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk0 : k.1 = 0
      · simp [hk0]
      · rw [dite_eq_right hk0, dite_eq_right hk0]
        simp only [map_mul, aeval_C, map_pow, aeval_X, Algebra.algebraMap_eq_smul_one,
          Matrix.smul_mul, one_mul, Matrix.smul_mulVec, A.invMatrix_pow_mulVec_e1 k.1 k.2,
          Fin.eta, smul_smul]
    rw [hsum]
    set S : Fin m → ℤ :=
      ∑ k : Fin m, if h : k.1 = 0 then (0 : Fin m → ℤ)
        else (A.g 0 * A.g ⟨m - k.1, by omega⟩) • Pi.single k 1
    simp only [stdBasisOne, neg_smul, sub_add_eq_add_sub, neg_add_cancel, zero_sub]
  ext i j
  have hcol : (Polynomial.aeval A.invMatrix A.invCharPoly).mulVec (Pi.single j 1) = 0 := by
    rw [← A.invMatrix_pow_mulVec_e1 j.1 j.2, Matrix.mulVec_mulVec]
    have hcomm : Polynomial.aeval A.invMatrix A.invCharPoly * A.invMatrix ^ j.1 =
        A.invMatrix ^ j.1 * Polynomial.aeval A.invMatrix A.invCharPoly := by
      have h1 : Polynomial.aeval A.invMatrix (A.invCharPoly * X ^ j.1) =
          Polynomial.aeval A.invMatrix (X ^ j.1 * A.invCharPoly) := by rw [mul_comm]
      simpa only [map_mul, map_pow, aeval_X] using h1
    rw [hcomm, ← Matrix.mulVec_mulVec, he1, Matrix.mulVec_zero]
  have hi := congrFun hcol i
  rw [Matrix.mulVec_single_one] at hi
  simpa only [Matrix.col_apply, Pi.zero_apply, Matrix.zero_apply] using hi

private theorem eq_of_monic_dvd_monic_eq_natDegree {K : Type*} [Field K] {f g : K[X]}
    (hf : f.Monic) (hg : g.Monic) (hdvd : f ∣ g) (hdeg : f.natDegree = g.natDegree) :
    f = g := by
  rcases hdvd with ⟨q, hq⟩
  have hqne : q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hq
    exact hg.ne_zero hq
  have hqdeg : q.natDegree = 0 := by
    have h := congrArg Polynomial.natDegree hq
    rw [Polynomial.natDegree_mul hf.ne_zero hqne, hdeg] at h
    omega
  have hq0 : q.coeff 0 = 1 := by
    have hlc := congrArg Polynomial.leadingCoeff hq
    rw [Polynomial.leadingCoeff_mul, hg.leadingCoeff, hf.leadingCoeff, one_mul,
      Polynomial.leadingCoeff, hqdeg] at hlc
    exact hlc.symm
  have hq1 : q = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hqdeg, hq0, map_one]
  rw [hq, hq1, mul_one]

/-- The characteristic polynomial of `A⁻¹` equals `χ*` (`main.tex:652-653`). -/
theorem invMatrix_charpoly : A.invMatrix.charpoly = A.invCharPoly := by
  let M : Matrix (Fin m) (Fin m) ℚ := A.invMatrix.map (Int.castRingHom ℚ)
  have hM : Polynomial.aeval M (A.invCharPoly.map (Int.castRingHom ℚ)) = 0 := by
    let φ : Matrix (Fin m) (Fin m) ℤ →+* Matrix (Fin m) (Fin m) ℚ :=
      RingHom.mapMatrix (Int.castRingHom ℚ)
    have h1 : φ (Polynomial.aeval A.invMatrix A.invCharPoly) = 0 := by
      rw [A.aeval_invCharPoly_invMatrix, map_zero]
    have hcomp : φ.comp (algebraMap ℤ (Matrix (Fin m) (Fin m) ℤ)) =
        (algebraMap ℚ (Matrix (Fin m) (Fin m) ℚ)).comp (Int.castRingHom ℚ) := by
      ext z
      simp [φ]
    have h2 : φ (Polynomial.aeval A.invMatrix A.invCharPoly) =
        Polynomial.aeval M (A.invCharPoly.map (Int.castRingHom ℚ)) := by
      rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.eval₂_map,
        hcomp]
      rfl
    rw [← h2]
    exact h1
  have hint : IsIntegral ℚ M := IsIntegral.of_finite ℚ M
  have hdvd1 : minpoly ℚ M ∣ A.invCharPoly.map (Int.castRingHom ℚ) := minpoly.dvd ℚ M hM
  have hmon_inv : (A.invCharPoly.map (Int.castRingHom ℚ)).Monic := A.invCharPoly_monic.map _
  have hmin_eq : minpoly ℚ M = A.invCharPoly.map (Int.castRingHom ℚ) := by
    have hmin_mon : (minpoly ℚ M).Monic := minpoly.monic hint
    have hmin_nu : ¬ IsUnit (minpoly ℚ M) := by
      intro hu
      have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
      have hpos := minpoly.natDegree_pos hint
      omega
    rcases hdvd1 with ⟨q, hq⟩
    rcases A.invCharPoly_irreducible_rat.isUnit_or_isUnit hq with hu | hqu
    · exact absurd hu hmin_nu
    · have hqdeg : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hqu
      have hq0 : q.coeff 0 = 1 := by
        have hlc := congrArg Polynomial.leadingCoeff hq
        rw [Polynomial.leadingCoeff_mul, hmon_inv.leadingCoeff, hmin_mon.leadingCoeff, one_mul,
          Polynomial.leadingCoeff, hqdeg] at hlc
        exact hlc.symm
      have hq1 : q = 1 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hqdeg, hq0, map_one]
      rw [hq, hq1, mul_one]
  have hdvd2 : A.invCharPoly.map (Int.castRingHom ℚ) ∣ M.charpoly := by
    rw [← hmin_eq]
    exact Matrix.minpoly_dvd_charpoly M
  have hdeg_char : M.charpoly.natDegree = m := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hdeg_inv : (A.invCharPoly.map (Int.castRingHom ℚ)).natDegree = m := by
    rw [A.invCharPoly_monic.natDegree_map, A.invCharPoly_natDegree]
  have hchar_rat : A.invCharPoly.map (Int.castRingHom ℚ) = M.charpoly :=
    eq_of_monic_dvd_monic_eq_natDegree hmon_inv (Matrix.charpoly_monic M) hdvd2
      (by rw [hdeg_inv, hdeg_char])
  have hmap_char : A.invMatrix.charpoly.map (Int.castRingHom ℚ) = M.charpoly :=
    (Matrix.charpoly_map (Int.castRingHom ℚ) (M := A.invMatrix)).symm
  rw [← hchar_rat] at hmap_char
  exact Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective hmap_char

/-- The characteristic polynomial of `A` equals `χ` (`main.tex:388-391`). -/
theorem toMatrix_charpoly : A.toMatrix.charpoly = A.chi := by
  let M : Matrix (Fin m) (Fin m) ℚ := A.invMatrix.map (Int.castRingHom ℚ)
  have hAM : A.toMatrix * M = 1 := A.toMatrix_mul_invMatrix
  have hpow_mul : ∀ k : ℕ, k ≤ m → A.toMatrix ^ m * M ^ k = A.toMatrix ^ (m - k) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' : k ≤ m := by omega
      have hsub : m - k = (m - (k + 1)) + 1 := by omega
      rw [pow_succ, ← mul_assoc, ih hk', hsub, pow_succ, mul_assoc, hAM, mul_one]
  have hM_ann : Polynomial.aeval M (A.invCharPoly.map (Int.castRingHom ℚ)) = 0 := by
    rw [← A.invMatrix_charpoly]
    have h1 : A.invMatrix.charpoly.map (Int.castRingHom ℚ) = M.charpoly :=
      (Matrix.charpoly_map (Int.castRingHom ℚ) (M := A.invMatrix)).symm
    rw [h1]
    exact Matrix.aeval_self_charpoly M
  have hA_ann : Polynomial.aeval A.toMatrix A.chi = 0 := by
    have hprod :
        A.toMatrix ^ m * Polynomial.aeval M (A.invCharPoly.map (Int.castRingHom ℚ)) = 0 := by
      rw [hM_ann, mul_zero]
    have hlhs :
        A.toMatrix ^ m * Polynomial.aeval M (A.invCharPoly.map (Int.castRingHom ℚ)) =
          1 + (2 * (A.g 0 : ℚ)) • A.toMatrix ^ m +
            ∑ k : Fin m, if h : k.1 = 0 then (0 : Matrix (Fin m) (Fin m) ℚ)
              else ((A.g 0 : ℚ) * (A.g k : ℚ)) • A.toMatrix ^ (k : ℕ) := by
      unfold invCharPoly
      rw [Polynomial.map_add, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_C, Polynomial.map_sum, map_add, map_add, map_pow, aeval_X, aeval_C,
        map_sum, mul_add, mul_add, hpow_mul m (le_refl m), Nat.sub_self, pow_zero,
        Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, mul_one, Finset.mul_sum]
      have hcast2 : ((Int.castRingHom ℚ) (2 * A.g 0)) = 2 * (A.g 0 : ℚ) := by
        simp [Int.cast_mul]
      rw [hcast2]
      congr 1
      let e : Fin m ≃ Fin m :=
        { toFun := fun k ↦ if h : k.1 = 0 then 0 else ⟨m - k.1, by omega⟩
          invFun := fun k ↦ if h : k.1 = 0 then 0 else ⟨m - k.1, by omega⟩
          left_inv := fun k ↦ by
            by_cases hk0 : k.1 = 0
            · exact Fin.ext (by simp [hk0])
            · have hne : m - k.1 ≠ 0 := by omega
              ext; simp [hk0, hne]; omega
          right_inv := fun k ↦ by
            by_cases hk0 : k.1 = 0
            · exact Fin.ext (by simp [hk0])
            · have hne : m - k.1 ≠ 0 := by omega
              ext; simp [hk0, hne]; omega }
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk0 : k.1 = 0
      · have he0 : e k = 0 := by
          change (if h : k.1 = 0 then (0 : Fin m) else ⟨m - k.1, by omega⟩) = 0
          rw [dite_eq_left hk0]
        rw [he0, dite_eq_left hk0]
        simp
      · have hek_eq : e k = ⟨m - k.1, by omega⟩ := by
          change (if h : k.1 = 0 then (0 : Fin m) else ⟨m - k.1, by omega⟩) = _
          rw [dite_eq_right hk0]
        have hek : (e k).1 = m - k.1 := by rw [hek_eq]
        have hek0 : (e k).1 ≠ 0 := by omega
        rw [dite_eq_right hek0, dite_eq_right hk0, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.map_pow, Polynomial.map_X, map_mul, aeval_C, map_pow, aeval_X,
          Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, one_mul, Matrix.mul_smul,
          hpow_mul (e k).1 (le_of_lt (e k).2)]
        have hsub : m - (e k).1 = k.1 := by omega
        have hidx : (⟨m - (e k).1, by omega⟩ : Fin m) = k := Fin.ext hsub
        rw [hidx]
        congr 1
        · simp [Int.cast_mul]
        · rw [hsub]
    have hrhs :
        (2 * (A.g 0 : ℚ)) • Polynomial.aeval A.toMatrix A.chi =
          1 + (2 * (A.g 0 : ℚ)) • A.toMatrix ^ m +
            ∑ k : Fin m, if h : k.1 = 0 then (0 : Matrix (Fin m) (Fin m) ℚ)
              else ((A.g 0 : ℚ) * (A.g k : ℚ)) • A.toMatrix ^ (k : ℕ) := by
      unfold chi chiPoly
      rw [map_add, map_pow, aeval_X, map_mul, aeval_C, map_sum,
        Algebra.algebraMap_eq_smul_one, smul_add, Matrix.smul_mul, one_mul, smul_smul,
        Finset.smul_sum]
      have hterm :
          (∑ k : Fin m,
              (2 * (A.g 0 : ℚ) * (1 / 2 : ℚ)) •
                Polynomial.aeval A.toMatrix (C (A.g k : ℚ) * X ^ (k : ℕ))) =
            ∑ k : Fin m, ((A.g 0 : ℚ) * (A.g k : ℚ)) • A.toMatrix ^ (k : ℕ) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_mul, aeval_C, map_pow, aeval_X, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
          one_mul, smul_smul]
        congr 1
        ring
      rw [hterm]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin m))]
      have hsq : (A.g 0 : ℚ) * (A.g 0 : ℚ) = 1 := by exact_mod_cast A.g0_sq
      have h0eq : ((A.g 0 : ℚ) * (A.g 0 : ℚ)) • A.toMatrix ^ ((0 : Fin m) : ℕ) = 1 := by
        rw [hsq, Fin.val_zero, pow_zero, one_smul]
      rw [h0eq]
      have hsum_eq :
          (∑ k ∈ Finset.univ.erase (0 : Fin m),
              ((A.g 0 : ℚ) * (A.g k : ℚ)) • A.toMatrix ^ (k : ℕ)) =
            ∑ k : Fin m, if h : k.1 = 0 then (0 : Matrix (Fin m) (Fin m) ℚ)
              else ((A.g 0 : ℚ) * (A.g k : ℚ)) • A.toMatrix ^ (k : ℕ) := by
        symm
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin m))]
        simp only [Fin.val_zero, ↓reduceDIte, zero_add]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk0 : k.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)
        rw [dite_eq_right hk0]
      rw [hsum_eq]
      set S : Matrix (Fin m) (Fin m) ℚ :=
        ∑ k : Fin m, if h : k.1 = 0 then (0 : Matrix (Fin m) (Fin m) ℚ)
          else ((A.g 0 : ℚ) * (A.g k : ℚ)) • A.toMatrix ^ (k : ℕ)
      abel
    rw [hlhs, ← hrhs] at hprod
    have hunit : (2 * (A.g 0 : ℚ)) ≠ 0 := by
      have hg0 : (A.g 0 : ℚ) ≠ 0 := by exact_mod_cast A.g0_ne_zero
      exact mul_ne_zero two_ne_zero hg0
    exact (smul_eq_zero.mp hprod).resolve_left hunit
  have hint : IsIntegral ℚ A.toMatrix := IsIntegral.of_finite ℚ A.toMatrix
  have hdvd1 : minpoly ℚ A.toMatrix ∣ A.chi := minpoly.dvd ℚ A.toMatrix hA_ann
  have hmin_eq : minpoly ℚ A.toMatrix = A.chi := by
    have hmin_mon : (minpoly ℚ A.toMatrix).Monic := minpoly.monic hint
    have hmin_nu : ¬ IsUnit (minpoly ℚ A.toMatrix) := by
      intro hu
      have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
      have hpos := minpoly.natDegree_pos hint
      omega
    rcases hdvd1 with ⟨q, hq⟩
    rcases A.irreducible_chi.isUnit_or_isUnit hq with hu | hqu
    · exact absurd hu hmin_nu
    · have hqdeg : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hqu
      have hq0 : q.coeff 0 = 1 := by
        have hlc := congrArg Polynomial.leadingCoeff hq
        rw [Polynomial.leadingCoeff_mul, A.chi_monic.leadingCoeff, hmin_mon.leadingCoeff,
          one_mul, Polynomial.leadingCoeff, hqdeg] at hlc
        exact hlc.symm
      have hq1 : q = 1 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hqdeg, hq0, map_one]
      rw [hq, hq1, mul_one]
  have hdvd2 : A.chi ∣ A.toMatrix.charpoly := by
    rw [← hmin_eq]
    exact Matrix.minpoly_dvd_charpoly A.toMatrix
  exact (eq_of_monic_dvd_monic_eq_natDegree A.chi_monic (Matrix.charpoly_monic A.toMatrix) hdvd2
    (by rw [A.chi_natDegree, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin])).symm

/-- The determinant of `A⁻¹` equals `(-1)^m * 2 g_0`. -/
theorem invMatrix_det : A.invMatrix.det = (-1 : ℤ) ^ m * (2 * A.g 0) := by
  rw [Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin, A.invMatrix_charpoly,
    A.invCharPoly_coeff_zero]

/-! ### The cyclic `ℤ[x] / (χ*)`-module identification -/

/-- The quotient ring `ℤ[x] / (χ*)`, represented canonically as `AdjoinRoot A.invCharPoly`
(`main.tex:651-655`). -/
abbrev QuotRing : Type :=
  AdjoinRoot A.invCharPoly

instance instIsDomainQuotRing : IsDomain A.QuotRing :=
  AdjoinRoot.isDomain_of_prime A.invCharPoly_prime

/-- The generator `x = A⁻¹` inside `ℤ[x] / (χ*)`. -/
noncomputable abbrev quotX : A.QuotRing :=
  AdjoinRoot.root A.invCharPoly

theorem quotX_ne_zero : A.quotX ≠ 0 := by
  intro h
  have hev : A.invCharPoly.eval₂ (AdjoinRoot.of A.invCharPoly) A.quotX = 0 :=
    AdjoinRoot.eval₂_root A.invCharPoly
  have h0 : A.invCharPoly.eval₂ (AdjoinRoot.of A.invCharPoly) 0 =
      AdjoinRoot.of A.invCharPoly (2 * A.g 0) := by
    rw [Polynomial.eval₂_at_zero, A.invCharPoly_coeff_zero]
  rw [h, h0] at hev
  have hdegpos : 0 < A.invCharPoly.degree := by
    rw [Polynomial.degree_eq_natDegree A.invCharPoly_monic.ne_zero, A.invCharPoly_natDegree]
    exact_mod_cast m_pos (m := m)
  have hinj := AdjoinRoot.of.injective_of_monic_of_degree_pos A.invCharPoly_monic hdegpos
  have h2g0 : 2 * A.g 0 = 0 := hinj (by simpa only [map_zero] using hev)
  have := A.g0_ne_zero
  omega

/-- The `ℤ`-basis `1, x, …, x^{m-1}` of `ℤ[x] / (χ*)`. -/
noncomputable def quotBasis : Module.Basis (Fin m) ℤ A.QuotRing :=
  (AdjoinRoot.powerBasis' A.invCharPoly_monic).basis.reindex
    (finCongr A.invCharPoly_natDegree)

@[simp] theorem quotBasis_apply (i : Fin m) :
    A.quotBasis i = A.quotX ^ (i : ℕ) := by
  rw [quotBasis, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen]
  rfl

/-- The `ℤ`-linear equivalence identifying `ℤ^m` with `ℤ[x] / (χ*)` via
`v ↦ ∑ i, v_i x^i` (`main.tex:651-655`). -/
noncomputable def vecEquivQuot : (Fin m → ℤ) ≃ₗ[ℤ] A.QuotRing :=
  A.quotBasis.equivFun.symm

theorem vecEquivQuot_apply (v : Fin m → ℤ) :
    A.vecEquivQuot v = ∑ i : Fin m, v i • A.quotX ^ (i : ℕ) := by
  simp [vecEquivQuot, Module.Basis.equivFun_symm_apply]

@[simp] theorem vecEquivQuot_single (i : Fin m) :
    A.vecEquivQuot (Pi.single i 1) = A.quotX ^ (i : ℕ) := by
  rw [A.vecEquivQuot_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · simp

@[simp] theorem vecEquivQuot_e1 : A.vecEquivQuot (stdBasisOne m) = 1 := by
  rw [stdBasisOne, A.vecEquivQuot_single 0]
  simp

theorem vecEquivQuot_symm_one : A.vecEquivQuot.symm 1 = stdBasisOne m := by
  apply A.vecEquivQuot.injective
  simp

theorem vecEquivQuot_invMatrix_mulVec (v : Fin m → ℤ) :
    A.vecEquivQuot (A.invMatrix.mulVec v) = A.quotX * A.vecEquivQuot v := by
  have hm := m_pos (m := m)
  have hbasis : ∀ j : Fin m,
      A.vecEquivQuot (A.invMatrix.mulVec (Pi.single j 1)) =
        A.quotX * A.vecEquivQuot (Pi.single j 1) := by
    intro j
    by_cases hj : j.1 + 1 < m
    · rw [A.invMatrix_mulVec_single_lt hj, A.vecEquivQuot_single, A.vecEquivQuot_single]
      simp [pow_succ']
    · have hjeq : j = ⟨m - 1, Nat.sub_lt hm one_pos⟩ := by
        ext; dsimp only; omega
      rw [hjeq, A.invMatrix_mulVec_last, map_sub, map_smul, map_sum, A.vecEquivQuot_single,
        A.vecEquivQuot_single]
      simp only [Fin.val_zero, pow_zero, zsmul_eq_mul, mul_one, ← pow_succ']
      have hm1 : m - 1 + 1 = m := by omega
      rw [hm1]
      let f : ℤ[X] →+* A.QuotRing :=
        Polynomial.eval₂RingHom (AdjoinRoot.of A.invCharPoly) A.quotX
      have hroot : f (X ^ m + C (2 * A.g 0) +
          ∑ k : Fin m, if h : k.1 = 0 then (0 : ℤ[X])
            else C (A.g 0 * A.g ⟨m - k.1, by omega⟩) * X ^ (k : ℕ)) = 0 :=
        AdjoinRoot.eval₂_root A.invCharPoly
      rw [map_add, map_add, map_pow, map_sum] at hroot
      have hfx : f X = A.quotX := Polynomial.eval₂_X _ _
      have hfc : f (C (2 * A.g 0)) = ((2 * A.g 0 : ℤ) : A.QuotRing) := by
        change (C (2 * A.g 0)).eval₂ (AdjoinRoot.of A.invCharPoly) A.quotX = _
        rw [Polynomial.eval₂_C]
        rfl
      have hevsum :
          (∑ k : Fin m, f (if h : k.1 = 0 then (0 : ℤ[X])
              else C (A.g 0 * A.g ⟨m - k.1, by omega⟩) * X ^ (k : ℕ))) =
          ∑ k : Fin m, A.vecEquivQuot (if h : k.1 = 0 then (0 : Fin m → ℤ)
            else (A.g 0 * A.g ⟨m - k.1, by omega⟩) • Pi.single k 1) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk0 : k.1 = 0
        · simp [hk0]
        · rw [dite_eq_right hk0, dite_eq_right hk0, map_smul, A.vecEquivQuot_single]
          simp only [f, Polynomial.coe_eval₂RingHom, eval₂_mul, eval₂_C, eval₂_X_pow, zsmul_eq_mul]
          rfl
      rw [hfx, hfc, hevsum] at hroot
      rw [Int.cast_neg]
      linear_combination -hroot
  have hv : v = ∑ j : Fin m, v j • Pi.single j (1 : ℤ) := by
    ext i
    simp [Pi.single_apply]
  conv_lhs => rw [hv, Matrix.mulVec_sum]
  conv_rhs => rw [hv, map_sum, Finset.mul_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mulVec_smul, map_smul, map_smul, hbasis j, mul_smul_comm]

theorem vecEquivQuot_symm_mul_quotX (r : A.QuotRing) :
    A.vecEquivQuot.symm (A.quotX * r) = A.invMatrix.mulVec (A.vecEquivQuot.symm r) := by
  apply A.vecEquivQuot.injective
  rw [A.vecEquivQuot_invMatrix_mulVec, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- Ring homomorphism `ℤ[x] / (χ*) → ZMod 2` extracting the constant term modulo 2 (well-defined
because `χ*(0) = 2 g_0 ≡ 0 (mod 2)`). -/
noncomputable def ev0Mod2 : A.QuotRing →+* ZMod 2 :=
  AdjoinRoot.lift (Int.castRingHom (ZMod 2)) 0 (by
    rw [Polynomial.eval₂_at_zero, A.invCharPoly_coeff_zero]
    change ((2 * A.g 0 : ℤ) : ZMod 2) = 0
    rw [Int.cast_mul]
    have h2 : ((2 : ℤ) : ZMod 2) = 0 := by decide
    rw [h2, zero_mul])

@[simp] theorem ev0Mod2_quotX : A.ev0Mod2 A.quotX = 0 :=
  AdjoinRoot.lift_root _

@[simp] theorem ev0Mod2_mk (p : ℤ[X]) :
    A.ev0Mod2 (AdjoinRoot.mk A.invCharPoly p) = (p.coeff 0 : ZMod 2) := by
  unfold ev0Mod2
  rw [AdjoinRoot.lift_mk, Polynomial.eval₂_at_zero]
  rfl

theorem ev0Mod2_vecEquivQuot (v : Fin m → ℤ) :
    A.ev0Mod2 (A.vecEquivQuot v) = (v 0 : ZMod 2) := by
  rw [A.vecEquivQuot_apply, map_sum]
  rw [Finset.sum_eq_single (0 : Fin m)]
  · simp [zsmul_eq_mul]
  · intro i _ hi
    have hi0 : (i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext h)
    rw [zsmul_eq_mul, map_mul, map_pow, ev0Mod2_quotX, zero_pow hi0, mul_zero]
  · simp

theorem even_zero_iff_ev0Mod2_eq_zero (v : Fin m → ℤ) :
    Even (v 0) ↔ A.ev0Mod2 (A.vecEquivQuot v) = 0 := by
  rw [A.ev0Mod2_vecEquivQuot, ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨k, hk⟩; exact ⟨k, by omega⟩
  · rintro ⟨k, hk⟩; exact ⟨k, by omega⟩

theorem odd_zero_iff_ev0Mod2_eq_one (v : Fin m → ℤ) :
    Odd (v 0) ↔ A.ev0Mod2 (A.vecEquivQuot v) = 1 := by
  rw [A.ev0Mod2_vecEquivQuot]
  constructor
  · rintro ⟨k, hk⟩
    rw [hk]
    push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp [h2]
  · intro h
    have hne : ¬ Even (v 0) := by
      intro hev
      have h0 := (A.even_zero_iff_ev0Mod2_eq_zero v).mp hev
      rw [A.ev0Mod2_vecEquivQuot] at h0
      rw [h0] at h
      exact absurd h (by decide)
    exact Int.not_even_iff_odd.mp hne

/-- Action of `r ∈ ℤ[x] / (χ*)` on `ℤ^m` via the cyclic module isomorphism (`main.tex:647-655`). -/
noncomputable def qmul (r : A.QuotRing) (v : Fin m → ℤ) : Fin m → ℤ :=
  A.vecEquivQuot.symm (r * A.vecEquivQuot v)

@[simp] theorem vecEquivQuot_qmul (r : A.QuotRing) (v : Fin m → ℤ) :
    A.vecEquivQuot (A.qmul r v) = r * A.vecEquivQuot v := by
  simp [qmul]

@[simp] theorem qmul_one (v : Fin m → ℤ) : A.qmul 1 v = v := by
  simp [qmul]

theorem qmul_mul (r s : A.QuotRing) (v : Fin m → ℤ) :
    A.qmul (r * s) v = A.qmul r (A.qmul s v) := by
  apply A.vecEquivQuot.injective
  simp [mul_assoc]

theorem qmul_add (r : A.QuotRing) (v w : Fin m → ℤ) :
    A.qmul r (v + w) = A.qmul r v + A.qmul r w := by
  apply A.vecEquivQuot.injective
  simp [mul_add]

theorem qmul_sub (r : A.QuotRing) (v w : Fin m → ℤ) :
    A.qmul r (v - w) = A.qmul r v - A.qmul r w := by
  apply A.vecEquivQuot.injective
  simp [mul_sub]

theorem qmul_neg (r : A.QuotRing) (v : Fin m → ℤ) :
    A.qmul r (-v) = -A.qmul r v := by
  apply A.vecEquivQuot.injective
  simp

theorem qmul_zero (r : A.QuotRing) : A.qmul r 0 = 0 := by
  apply A.vecEquivQuot.injective
  simp

theorem qmul_e1 (r : A.QuotRing) : A.qmul r (stdBasisOne m) = A.vecEquivQuot.symm r := by
  simp [qmul]

theorem qmul_quotX (v : Fin m → ℤ) : A.qmul A.quotX v = A.invMatrix.mulVec v := by
  apply A.vecEquivQuot.injective
  rw [vecEquivQuot_qmul, A.vecEquivQuot_invMatrix_mulVec]

theorem qmul_parity (r : A.QuotRing) (hr : A.ev0Mod2 r = 1) (v : Fin m → ℤ) :
    Even ((A.qmul r v) 0) ↔ Even (v 0) := by
  rw [A.even_zero_iff_ev0Mod2_eq_zero, A.even_zero_iff_ev0Mod2_eq_zero, vecEquivQuot_qmul,
    map_mul, hr, one_mul]

/-- The integral action of `A` on even vectors `v ∈ 2ℤ ⊕ ℤ^{m-1}` (`main.tex:394-397`). -/
def halfMul (v : Fin m → ℤ) : Fin m → ℤ :=
  fun i ↦
    -(A.g ⟨m - 1 - i.1, by omega⟩) * (v 0 / 2) +
      if h : i.1 + 1 < m then v ⟨i.1 + 1, h⟩ else 0

theorem halfMul_apply (v : Fin m → ℤ) (i : Fin m) :
    A.halfMul v i =
      -(A.g ⟨m - 1 - i.1, by omega⟩) * (v 0 / 2) +
        if h : i.1 + 1 < m then v ⟨i.1 + 1, h⟩ else 0 := by
  rfl

theorem halfMul_cast_eq_toMatrix_mulVec {v : Fin m → ℤ} (hv : Even (v 0)) :
    (fun i ↦ (A.halfMul v i : ℚ)) = A.toMatrix.mulVec (fun i ↦ (v i : ℚ)) := by
  rcases hv with ⟨k, hk⟩
  have hdiv : v 0 / 2 = k := by omega
  ext i
  rw [Matrix.mulVec, dotProduct]
  have hsum :
      ∑ j : Fin m, A.toMatrix i j * (v j : ℚ) =
        A.toMatrix i 0 * (v 0 : ℚ) +
        if h : i.1 + 1 < m then A.toMatrix i ⟨i.1 + 1, h⟩ * (v ⟨i.1 + 1, h⟩ : ℚ) else 0 := by
    have h0 : ∀ j : Fin m, j ≠ 0 → j.1 ≠ i.1 + 1 → A.toMatrix i j * (v j : ℚ) = 0 := by
      intro j hj0 hji
      have htm : A.toMatrix i j = 0 := by simp [toMatrix, hj0, Ne.symm hji]
      rw [htm, zero_mul]
    by_cases hi : i.1 + 1 < m
    · rw [dite_eq_left hi]
      let j₁ : Fin m := ⟨i.1 + 1, hi⟩
      have hne : (0 : Fin m) ≠ j₁ := fun h ↦ by have := congrArg Fin.val h; simp [j₁] at this
      rw [Finset.sum_eq_add (a := 0) (b := j₁) hne]
      · intro j _ hj; exact h0 j hj.1 (fun h ↦ hj.2 (Fin.ext h))
      · simp
      · simp
    · rw [dite_eq_right hi, add_zero, Finset.sum_eq_single (0 : Fin m)]
      · intro j _ hj0; exact h0 j hj0 (by omega)
      · simp
  rw [hsum]
  unfold halfMul
  rw [hdiv]
  have h0term : A.toMatrix i 0 * (v 0 : ℚ) = -(A.g ⟨m - 1 - i.1, by omega⟩ : ℚ) * (k : ℚ) := by
    simp only [toMatrix, Matrix.of_apply, Fin.val_zero, ↓reduceIte, hk]
    push_cast
    ring
  rw [h0term]
  by_cases hi : i.1 + 1 < m
  · rw [dite_eq_left hi, dite_eq_left hi]
    have hne : i.1 + 1 ≠ 0 := by omega
    simp only [toMatrix, Matrix.of_apply, hne, ↓reduceIte, one_mul]
    push_cast
    ring
  · rw [dite_eq_right hi, dite_eq_right hi]
    push_cast
    ring

theorem invMatrix_mulVec_halfMul {v : Fin m → ℤ} (hv : Even (v 0)) :
    A.invMatrix.mulVec (A.halfMul v) = v := by
  have hq : (fun i ↦ ((A.invMatrix.mulVec (A.halfMul v)) i : ℚ)) = (fun i ↦ (v i : ℚ)) := by
    have h1 : (fun i ↦ ((A.invMatrix.mulVec (A.halfMul v)) i : ℚ)) =
        (A.invMatrix.map (Int.castRingHom ℚ)).mulVec (fun i ↦ (A.halfMul v i : ℚ)) := by
      ext i
      simp [Matrix.mulVec, dotProduct]
    rw [h1, A.halfMul_cast_eq_toMatrix_mulVec hv, Matrix.mulVec_mulVec,
      A.invMatrix_mul_toMatrix, Matrix.one_mulVec]
  ext i
  exact Int.cast_injective (congrFun hq i)

theorem halfMul_invMatrix_mulVec (w : Fin m → ℤ) :
    A.halfMul (A.invMatrix.mulVec w) = w := by
  have hev : Even ((A.invMatrix.mulVec w) 0) := by
    rw [A.even_zero_iff_ev0Mod2_eq_zero, A.vecEquivQuot_invMatrix_mulVec, map_mul,
      ev0Mod2_quotX, zero_mul]
  have h1 := A.invMatrix_mulVec_halfMul hev
  have hq : (A.invMatrix.map (Int.castRingHom ℚ)).mulVec
      (fun i ↦ (A.halfMul (A.invMatrix.mulVec w) i : ℚ)) =
      (A.invMatrix.map (Int.castRingHom ℚ)).mulVec (fun i ↦ (w i : ℚ)) := by
    ext i
    have hi := congrArg (fun u : Fin m → ℤ ↦ (u i : ℚ)) h1
    simpa [Matrix.mulVec, dotProduct] using hi
  have hq2 := congrArg (A.toMatrix.mulVec) hq
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, A.toMatrix_mul_invMatrix,
    Matrix.one_mulVec, Matrix.one_mulVec] at hq2
  ext i
  exact Int.cast_injective (congrFun hq2 i)

theorem quotX_mul_vecEquivQuot_halfMul {v : Fin m → ℤ} (hv : Even (v 0)) :
    A.quotX * A.vecEquivQuot (A.halfMul v) = A.vecEquivQuot v := by
  rw [← A.vecEquivQuot_invMatrix_mulVec, A.invMatrix_mulVec_halfMul hv]

theorem halfMul_zero : A.halfMul 0 = 0 := by
  ext i
  simp [halfMul]

theorem halfMul_add {v w : Fin m → ℤ} (hv : Even (v 0)) (hw : Even (w 0)) :
    A.halfMul (v + w) = A.halfMul v + A.halfMul w := by
  have hvw : Even ((v + w) 0) := hv.add hw
  apply A.vecEquivQuot.injective
  apply mul_left_cancel₀ A.quotX_ne_zero
  rw [A.quotX_mul_vecEquivQuot_halfMul hvw, map_add, map_add, mul_add,
    A.quotX_mul_vecEquivQuot_halfMul hv, A.quotX_mul_vecEquivQuot_halfMul hw]

theorem halfMul_neg {v : Fin m → ℤ} (hv : Even (v 0)) :
    A.halfMul (-v) = -A.halfMul v := by
  have hnv : Even ((-v) 0) := hv.neg
  apply A.vecEquivQuot.injective
  apply mul_left_cancel₀ A.quotX_ne_zero
  rw [A.quotX_mul_vecEquivQuot_halfMul hnv, map_neg, map_neg, mul_neg,
    A.quotX_mul_vecEquivQuot_halfMul hv]

/-- `halfMul` commutes with `qmul r` on even vectors (`main.tex:697`, `main.tex:701`). -/
theorem halfMul_qmul (r : A.QuotRing) {v : Fin m → ℤ} (hv : Even (v 0)) :
    A.halfMul (A.qmul r v) = A.qmul r (A.halfMul v) := by
  have hrv : Even ((A.qmul r v) 0) := by
    rw [A.even_zero_iff_ev0Mod2_eq_zero, vecEquivQuot_qmul, map_mul,
      (A.even_zero_iff_ev0Mod2_eq_zero v).mp hv, mul_zero]
  apply A.vecEquivQuot.injective
  apply mul_left_cancel₀ A.quotX_ne_zero
  rw [A.quotX_mul_vecEquivQuot_halfMul hrv, vecEquivQuot_qmul, vecEquivQuot_qmul,
    ← mul_assoc, mul_comm A.quotX r, mul_assoc, A.quotX_mul_vecEquivQuot_halfMul hv]

/-- The matrix of left multiplication by `x ∈ ℤ[x]/(χ*)` on `ℤ^m`. -/
noncomputable def qmulMatrix (x : A.QuotRing) : Matrix (Fin m) (Fin m) ℤ :=
  LinearMap.toMatrix'
    (A.vecEquivQuot.symm.toLinearMap.comp
      ((Algebra.lmul ℤ A.QuotRing x).comp A.vecEquivQuot.toLinearMap))

theorem qmulMatrix_mulVec (x : A.QuotRing) (v : Fin m → ℤ) :
    (A.qmulMatrix x).mulVec v = A.qmul x v := by
  unfold qmulMatrix qmul
  rw [LinearMap.toMatrix'_mulVec]
  rfl

theorem qmulMatrix_mul (x y : A.QuotRing) :
    A.qmulMatrix (x * y) = A.qmulMatrix x * A.qmulMatrix y := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [A.qmulMatrix_mulVec, ← Matrix.mulVec_mulVec, A.qmulMatrix_mulVec, A.qmulMatrix_mulVec,
    A.qmul_mul]

theorem qmulMatrix_quotX : A.qmulMatrix A.quotX = A.invMatrix := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [A.qmulMatrix_mulVec, A.qmul_quotX]

theorem qmulMatrix_det_ne_zero {x : A.QuotRing} (hx : x ≠ 0) :
    (A.qmulMatrix x).det ≠ 0 := by
  let K := AdjoinRoot (A.invCharPoly.map (Int.castRingHom ℚ))
  have : Fact (Irreducible (A.invCharPoly.map (Int.castRingHom ℚ))) :=
    ⟨A.invCharPoly_irreducible_rat⟩
  let ι : A.QuotRing →+* K := AdjoinRoot.map (Int.castRingHom ℚ) A.invCharPoly _ (dvd_refl _)
  let hpb := AdjoinRoot.powerBasis (A.invCharPoly_irreducible_rat.ne_zero)
  have hdeg : hpb.dim = m := by
    change (A.invCharPoly.map (Int.castRingHom ℚ)).natDegree = m
    rw [A.invCharPoly_monic.natDegree_map, A.invCharPoly_natDegree]
  let B : Module.Basis (Fin m) ℚ K := hpb.basis.reindex (finCongr hdeg)
  have hB : ∀ i : Fin m, B i =
      AdjoinRoot.root (A.invCharPoly.map (Int.castRingHom ℚ)) ^ (i : ℕ) := by
    intro i
    rw [show B i = hpb.basis ((finCongr hdeg).symm i) from Module.Basis.reindex_apply _ _ i,
      PowerBasis.basis_eq_pow]
    simp [hpb]
  have hι_inj : Function.Injective ι := by
    intro a b hab
    have hsub : ι (a - b) = 0 := by rw [map_sub, hab, sub_self]
    refine sub_eq_zero.mp ?_
    set c := a - b
    have hc : c = A.vecEquivQuot (A.vecEquivQuot.symm c) := (A.vecEquivQuot.apply_symm_apply c).symm
    set v := A.vecEquivQuot.symm c
    have hlin : ∑ i : Fin m, (v i : ℚ) • B i = 0 := by
      have h1 : ι c = ∑ i : Fin m, (v i : ℚ) • B i := by
        rw [hc, A.vecEquivQuot_apply, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hB i, zsmul_eq_mul, map_mul, map_pow, AdjoinRoot.map_root]
        have hcast : ι (v i : A.QuotRing) = ((v i : ℚ) : K) := by
          change ι (AdjoinRoot.of A.invCharPoly (v i)) =
            AdjoinRoot.of (A.invCharPoly.map (Int.castRingHom ℚ)) (v i : ℚ)
          rw [AdjoinRoot.map_of]
          rfl
        rw [hcast, Algebra.smul_def]
        rfl
      rw [← h1]
      exact hsub
    have hv0 : v = 0 := by
      ext i
      have hi := (Fintype.linearIndependent_iff.mp B.linearIndependent) (fun j ↦ (v j : ℚ)) hlin i
      exact Int.cast_injective hi
    rw [hc, hv0, map_zero]
  have hιx : ι x ≠ 0 := fun h ↦ hx (hι_inj (by rw [h, map_zero]))
  intro hdet0
  have hdetQ : ((A.qmulMatrix x).map (Int.castRingHom ℚ)).det = 0 := by
    change ((Int.castRingHom ℚ).mapMatrix (A.qmulMatrix x)).det = 0
    rw [← RingHom.map_det, hdet0, map_zero]
  obtain ⟨w, hwne, hMw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetQ
  have hsumK : ι x * (∑ i : Fin m, w i • B i) = 0 := by
    have hbasis_mul : ∀ j : Fin m,
        ι x * B j = ∑ i : Fin m, ((A.qmulMatrix x i j : ℤ) : ℚ) • B i := by
      intro j
      have h1 : x * A.quotX ^ (j : ℕ) = A.vecEquivQuot (A.qmul x (Pi.single j 1)) := by
        rw [vecEquivQuot_qmul, A.vecEquivQuot_single]
      have h2 := congrArg ι h1
      rw [map_mul, map_pow, AdjoinRoot.map_root] at h2
      rw [hB j, h2, ← A.qmulMatrix_mulVec, A.vecEquivQuot_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hB i, Matrix.mulVec_single_one, Matrix.col_apply, zsmul_eq_mul, map_mul, map_pow,
        AdjoinRoot.map_root]
      have hcast : ι ((A.qmulMatrix x i j : ℤ) : A.QuotRing) =
          (((A.qmulMatrix x i j : ℤ) : ℚ) : K) := by
        change ι (AdjoinRoot.of A.invCharPoly (A.qmulMatrix x i j)) =
          AdjoinRoot.of (A.invCharPoly.map (Int.castRingHom ℚ)) ((A.qmulMatrix x i j : ℤ) : ℚ)
        rw [AdjoinRoot.map_of]
        rfl
      rw [hcast, Algebra.smul_def]
      rfl
    rw [Finset.mul_sum]
    calc ∑ j : Fin m, ι x * (w j • B j)
        = ∑ j : Fin m, w j • (ι x * B j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Algebra.mul_smul_comm]
      _ = ∑ j : Fin m, w j • ∑ i : Fin m, ((A.qmulMatrix x i j : ℤ) : ℚ) • B i := by
          refine Finset.sum_congr rfl fun j _ ↦ by rw [hbasis_mul j]
      _ = ∑ i : Fin m, (∑ j : Fin m, ((A.qmulMatrix x i j : ℤ) : ℚ) * w j) • B i := by
          simp_rw [Finset.smul_sum, smul_smul, Finset.sum_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm]
      _ = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hi := congrFun hMw i
          simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, eq_intCast,
            Pi.zero_apply] at hi
          rw [hi, zero_smul]
  have hwK : ∑ i : Fin m, w i • B i = 0 := (mul_eq_zero.mp hsumK).resolve_left hιx
  have hw0 : w = 0 := by
    ext i
    exact (Fintype.linearIndependent_iff.mp B.linearIndependent) w hwK i
  exact hwne hw0

/-- No nonzero element of `ℤ[x] / (χ*)` is divisible by `x^k` for all `k : ℕ`. -/
theorem eq_zero_of_forall_quotX_pow_dvd {x : A.QuotRing}
    (hdvd : ∀ k : ℕ, A.quotX ^ k ∣ x) : x = 0 := by
  by_contra hx
  have hdet_ne : (A.qmulMatrix x).det ≠ 0 := A.qmulMatrix_det_ne_zero hx
  have h2pow : ∀ k : ℕ, (2 : ℤ) ^ k ∣ (A.qmulMatrix x).det := by
    intro k
    obtain ⟨y, hy⟩ := hdvd k
    have hmul : A.qmulMatrix x = A.invMatrix ^ k * A.qmulMatrix y := by
      have hpow : ∀ n : ℕ, A.qmulMatrix (A.quotX ^ n) = A.invMatrix ^ n := by
        intro n
        induction n with
        | zero =>
          apply Matrix.ext_of_mulVec_single
          intro j
          rw [pow_zero, pow_zero, A.qmulMatrix_mulVec, A.qmul_one, Matrix.one_mulVec]
        | succ n ih =>
          rw [pow_succ, pow_succ, A.qmulMatrix_mul, ih, A.qmulMatrix_quotX]
      rw [hy, A.qmulMatrix_mul, hpow k]
    rw [hmul, Matrix.det_mul, Matrix.det_pow, A.invMatrix_det]
    have h2dvd : (2 : ℤ) ∣ (-1 : ℤ) ^ m * (2 * A.g 0) :=
      ⟨(-1 : ℤ) ^ m * A.g 0, by ring⟩
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd h2dvd k) _
  have hnat : ∀ k : ℕ, 2 ^ k ∣ (A.qmulMatrix x).det.natAbs := by
    intro k
    have := h2pow k
    exact Int.natCast_dvd.mp (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using this)
  have hpos : 0 < (A.qmulMatrix x).det.natAbs := Int.natAbs_pos.mpr hdet_ne
  have hle : 2 ^ (A.qmulMatrix x).det.natAbs ≤ (A.qmulMatrix x).det.natAbs :=
    Nat.le_of_dvd hpos (hnat (A.qmulMatrix x).det.natAbs)
  have hlt : (A.qmulMatrix x).det.natAbs < 2 ^ (A.qmulMatrix x).det.natAbs :=
    Nat.lt_two_pow_self
  omega

end HalfIntCompanion

end Papers.arxiv_1903_06997

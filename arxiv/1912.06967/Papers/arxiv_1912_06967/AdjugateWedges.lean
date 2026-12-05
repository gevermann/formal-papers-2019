module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malgorzata Stawiska, "A generalized
   eigenvector-eigenvalue identity from the viewpoint of exterior algebra", arXiv:1912.06967,
   https://arxiv.org/abs/1912.06967, DOI: https://doi.org/10.1007/s00006-025-01375-w. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1912_06967.Preliminaries
public import Papers.arxiv_1912_06967.CompoundAdjugate
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Characteristic Polynomial Derivatives and Wedge Factorization of Higher Adjugates

This module formalizes Example 2.6 (`main.tex:325–327`), Proposition 2.7 (`main.tex:331–348`),
and the first part of Section 3 ("Expressing eigenvectors in terms of eigenvalues":
characteristic polynomial expansion, Proposition 3.1 `main.tex:389–394`, and multiplicity
inequalities `main.tex:403`) of Malgorzata Stawiska, *"A generalized eigenvector-eigenvalue
identity from the viewpoint of exterior algebra"* (`arXiv:1912.06967v2`, *Advances in Applied
Clifford Algebras* (2025) 35:15), under standard Lean axioms.

## Main Definitions and Results

1. **Left and right eigenvectors, characteristic polynomial, and multiplicities
   (`main.tex:382–403`)**:
   * `transpose_mulVec_eq_smul_iff_vecMul_eq_smul` and `det_sub_smul_one_eq_zero_iff_rank_lt`:
     equivalence of left and transpose eigenvector formulations and rank characterization of
     eigenvalues.
   * `paperCharpoly`, `eval_paperCharpoly`, `paperCharpoly_eq_neg_one_pow_smul_charpoly`, and
     `paperCharpoly_transpose`: the paper's characteristic polynomial
     $P_A(\lambda) = \det(A - \lambda I_n)$ and its relation to `Matrix.charpoly`.
   * `rootMultiplicity_paperCharpoly_eq_rootMultiplicity_charpoly`,
     `rootMultiplicity_paperCharpoly_transpose`, `finrank_ker_transpose_sub_smul_one`, and
     `geom_multiplicity_le_rootMultiplicity`: equality of algebraic and geometric multiplicities
     for $A$ and $A^T$ and the fundamental inequality $\mathrm{null}(A - \lambda I) \le n_\lambda$.
2. **Characteristic polynomial expansion and higher Jacobi formula
   (Proposition 3.1, `main.tex:389–397`)**:
   * `det_sub_smul_one_eq_sum_trace_lexCompoundAdjugate`,
     `paperCharpoly_eq_sum_trace_lexCompoundAdjugate`, and `coeff_paperCharpoly_of_le`:
     expanding $P_A(\lambda) = \sum_{k=0}^n (-\lambda)^k \mathrm{tr}(\mathrm{adj}_k A)$.
   * `eval_iterate_derivative_paperCharpoly`, `eval_derivative_paperCharpoly`,
     `rootMultiplicity_paperCharpoly_eq_one_iff_trace_adjugate_ne_zero`, and
     `trace_lexCompoundAdjugate_ne_zero_of_rootMultiplicity_eq`:
     Proposition 3.1, proving
     $P_A^{(j)}(\lambda) = (-1)^j j!\,\mathrm{tr}(\mathrm{adj}_j(A - \lambda I_n))$ and
     the eigenvalue trace criteria.
3. **Rank-one outer-product factorization of the $k$-th adjugate
   (Example 2.6 and Proposition 2.7, `main.tex:325–348`)**:
   * `canonicalRankDiag`, `trailingStdBasis`, `lexCompoundAdjugate_canonicalRankDiag` (Example 2.6),
     `exists_units_mul_canonicalRankDiag_mul_units`,
     `exists_lexCompoundAdjugate_eq_vecMulVec_pluckerVec`,
     `lexCompoundAdjugate_eq_vecMulVec_wedges` (Proposition 2.7), and
     `exteriorPowerCoordsSubmodule` / `pluckerVec_basis_span_exteriorPower`:
     expressing $\mathrm{adj}_k(A)$ as an outer product of the Plücker vectors of bases of
     $\ker A$ and $\ker A^T$ whenever $\mathrm{rank}(A) = n - k$.
-/

public section

namespace Papers.arxiv_1912_06967

open Module Submodule LinearMap Matrix Polynomial
open scoped Matrix

/-! ## 1. Left and Right Eigenvectors, Characteristic Polynomial, and Multiplicities -/

/-- A vector `x` satisfies `Aᵀ *ᵥ x = μ • x` if and only if `x ᵥ* A = μ • x`. -/
theorem transpose_mulVec_eq_smul_iff_vecMul_eq_smul
    {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (x : Fin n → R) (μ : R) :
    Aᵀ *ᵥ x = μ • x ↔ x ᵥ* A = μ • x := by
  rw [Matrix.mulVec_transpose]

/-- Over a field `K`, a scalar `μ : K` is an eigenvalue of `A` in the sense that
`det(A - μ I_n) = 0` if and only if `rank(A - μ I_n) < n`. -/
theorem det_sub_smul_one_eq_zero_iff_rank_lt
    {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (μ : K) :
    (A - μ • (1 : Matrix (Fin n) (Fin n) K)).det = 0 ↔
      (A - μ • (1 : Matrix (Fin n) (Fin n) K)).rank < n := by
  simpa using Matrix.det_eq_zero_iff_rank_lt_card (A := A - μ • (1 : Matrix (Fin n) (Fin n) K))

/-- The characteristic polynomial in the paper's sign convention:
`P_A(X) = det(A - X I_n) ∈ R[X]`. -/
noncomputable def paperCharpoly {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) : Polynomial R :=
  (A.map Polynomial.C -
    (Polynomial.X : Polynomial R) • (1 : Matrix (Fin n) (Fin n) (Polynomial R))).det

/-- Definitional formula for `paperCharpoly`. -/
theorem paperCharpoly_def {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    paperCharpoly A =
      (A.map Polynomial.C -
        (Polynomial.X : Polynomial R) • (1 : Matrix (Fin n) (Fin n) (Polynomial R))).det := by
  rfl

/-- Evaluating `paperCharpoly A` at `μ : R` gives `det(A - μ I_n)`. -/
@[simp]
theorem eval_paperCharpoly {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (μ : R) :
    (paperCharpoly A).eval μ = (A - μ • (1 : Matrix (Fin n) (Fin n) R)).det := by
  rw [paperCharpoly_def, ← Polynomial.coe_evalRingHom,
    RingHom.map_det (Polynomial.evalRingHom μ)]
  congr 1
  ext i j
  by_cases hij : i = j <;> simp [hij]

/-- Relation between `paperCharpoly A = det(A - X I_n)` and Mathlib's
`A.charpoly = det(X I_n - A)`. -/
theorem paperCharpoly_eq_neg_one_pow_smul_charpoly
    {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    paperCharpoly A = (-1 : R) ^ n • A.charpoly := by
  rw [paperCharpoly_def, Matrix.charpoly, Matrix.charmatrix]
  have hneg : A.map Polynomial.C -
      (Polynomial.X : Polynomial R) • (1 : Matrix (Fin n) (Fin n) (Polynomial R)) =
      -(Matrix.scalar (Fin n) (Polynomial.X : Polynomial R) - A.map Polynomial.C) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hneg, Matrix.det_neg, Fintype.card_fin]
  simp [Polynomial.smul_eq_C_mul, RingHom.mapMatrix_apply]

/-- The characteristic polynomial `paperCharpoly` is invariant under matrix transpose. -/
@[simp]
theorem paperCharpoly_transpose {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    paperCharpoly Aᵀ = paperCharpoly A := by
  rw [paperCharpoly_eq_neg_one_pow_smul_charpoly, Matrix.charpoly_transpose,
    ← paperCharpoly_eq_neg_one_pow_smul_charpoly]

/-- Over a field `K`, the algebraic multiplicity (`rootMultiplicity`) of `μ` as a root of
`paperCharpoly A` agrees with its root multiplicity in `A.charpoly`. -/
theorem rootMultiplicity_paperCharpoly_eq_rootMultiplicity_charpoly
    {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (μ : K) :
    (paperCharpoly A).rootMultiplicity μ = A.charpoly.rootMultiplicity μ := by
  rw [paperCharpoly_eq_neg_one_pow_smul_charpoly, Polynomial.smul_eq_C_mul,
    Polynomial.rootMultiplicity_C_mul (pow_ne_zero n (neg_ne_zero.mpr one_ne_zero))]

/-- The algebraic multiplicity of `μ` is the same for `Aᵀ` and `A`. -/
theorem rootMultiplicity_paperCharpoly_transpose
    {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (μ : R) :
    (paperCharpoly Aᵀ).rootMultiplicity μ = (paperCharpoly A).rootMultiplicity μ := by
  rw [paperCharpoly_transpose]

/-- Over a field `K`, the geometric multiplicity of `μ` is the same for `Aᵀ` and `A`. -/
theorem finrank_ker_transpose_sub_smul_one
    {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (μ : K) :
    Module.finrank K (LinearMap.ker (Aᵀ - μ • 1).mulVecLin) =
      Module.finrank K (LinearMap.ker (A - μ • 1).mulVecLin) := by
  have hT : Aᵀ - μ • (1 : Matrix (Fin n) (Fin n) K) = (A - μ • 1)ᵀ := by
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one]
  have h1 := rank_add_nullity_eq (A - μ • 1)ᵀ
  have h2 := rank_add_nullity_eq (A - μ • 1)
  rw [Matrix.rank_transpose] at h1
  rw [hT]
  omega

/-! ## 2. Characteristic Polynomial Expansion and Higher Jacobi Formula (Proposition 3.1) -/

/-- Ring homomorphisms commute with the `p`-th compound adjugate `Matrix.lexCompoundAdjugate`. -/
theorem map_lexCompoundAdjugate {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {p n : ℕ} (hp : p ≤ n) (A : Matrix (Fin n) (Fin n) R) :
    (Matrix.lexCompoundAdjugate p hp A).map φ =
      Matrix.lexCompoundAdjugate p hp (A.map φ) := by
  ext r c
  rw [Matrix.map_apply, Matrix.lexCompoundAdjugate_apply, Matrix.lexCompoundAdjugate_apply,
    Matrix.lexComplCompound_apply, Matrix.lexComplCompound_apply, map_mul, map_mul,
    map_intCast, map_intCast, RingHom.map_det]
  rfl

/-- Ring homomorphisms commute with the trace of `Matrix.lexCompoundAdjugate`. -/
theorem map_trace_lexCompoundAdjugate {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {p n : ℕ} (hp : p ≤ n) (A : Matrix (Fin n) (Fin n) R) :
    φ (Matrix.lexCompoundAdjugate p hp A).trace =
      (Matrix.lexCompoundAdjugate p hp (A.map φ)).trace := by
  rw [← map_lexCompoundAdjugate φ hp A]
  simp [Matrix.trace]

/-- **Characteristic polynomial expansion, evaluation form (`main.tex:389–397`).**
For any square matrix `A : Matrix (Fin n) (Fin n) R` over a commutative ring `R` and `μ : R`,
`det(A - μ I_n) = ∑_{k=0}^n (-μ)^k tr(adj_k A)`. -/
theorem det_sub_smul_one_eq_sum_trace_lexCompoundAdjugate
    {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (μ : R) :
    (A - μ • (1 : Matrix (Fin n) (Fin n) R)).det =
      ∑ k : Fin (n + 1),
        (-μ) ^ k.1 * (Matrix.lexCompoundAdjugate k.1 (Nat.le_of_lt_succ k.2) A).trace := by
  have hsub : A - μ • (1 : Matrix (Fin n) (Fin n) R) = A + (-μ) • 1 := by
    rw [sub_eq_add_neg, neg_smul]
  rw [hsub, det_add_eq_sum_trace_lexCompoundAdjugate_mul_lexCompound]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.lexCompound_smul, Matrix.lexCompound_one, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_smul, smul_eq_mul]

/-- **Characteristic polynomial expansion, polynomial form (`main.tex:389–397`).**
`P_A(X) = ∑_{k=0}^n (-1)^k tr(adj_k A) X^k`. -/
theorem paperCharpoly_eq_sum_trace_lexCompoundAdjugate
    {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    paperCharpoly A =
      ∑ k : Fin (n + 1),
        Polynomial.C
          ((-1 : R) ^ k.1 *
            (Matrix.lexCompoundAdjugate k.1 (Nat.le_of_lt_succ k.2) A).trace) *
          Polynomial.X ^ k.1 := by
  rw [paperCharpoly_def,
    det_sub_smul_one_eq_sum_trace_lexCompoundAdjugate
      (A.map Polynomial.C) (Polynomial.X : Polynomial R)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← map_trace_lexCompoundAdjugate Polynomial.C (Nat.le_of_lt_succ k.2) A,
    map_mul, map_pow, map_neg, map_one]
  have hX : (-(Polynomial.X : Polynomial R)) = (-1 : Polynomial R) * Polynomial.X := by ring
  rw [hX, mul_pow]
  ring

private lemma coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (m : ℕ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

/-- The `k`-th coefficient of `paperCharpoly A` for `k ≤ n` is `(-1)^k tr(adj_k A)`. -/
theorem coeff_paperCharpoly_of_le
    {R : Type*} [CommRing R] {k n : ℕ} (hk : k ≤ n) (A : Matrix (Fin n) (Fin n) R) :
    (paperCharpoly A).coeff k =
      (-1 : R) ^ k * (Matrix.lexCompoundAdjugate k hk A).trace := by
  rw [paperCharpoly_eq_sum_trace_lexCompoundAdjugate, coeff_finset_sum]
  have hsum :
      (∑ i : Fin (n + 1),
        (Polynomial.C
          ((-1 : R) ^ i.1 *
            (Matrix.lexCompoundAdjugate i.1 (Nat.le_of_lt_succ i.2) A).trace) *
          Polynomial.X ^ i.1).coeff k) =
        (Polynomial.C
          ((-1 : R) ^ k * (Matrix.lexCompoundAdjugate k hk A).trace) *
          Polynomial.X ^ k).coeff k := by
    rw [Finset.sum_eq_single ⟨k, Nat.lt_succ_of_le hk⟩]
    · intro i _ hik
      rw [Polynomial.coeff_C_mul_X_pow]
      have hne : k ≠ i.1 := fun h ↦ hik (Fin.ext h.symm)
      simp [hne]
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  rw [hsum, Polynomial.coeff_C_mul_X_pow]
  simp

/-- Shifted characteristic polynomial identity:
`P_{A - μ I_n}(X) = P_A(μ + X)`. -/
theorem paperCharpoly_sub_smul_one
    {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (μ : R) :
    paperCharpoly (A - μ • (1 : Matrix (Fin n) (Fin n) R)) =
      (paperCharpoly A).comp (Polynomial.C μ + Polynomial.X) := by
  let φ : Polynomial R →+* Polynomial R :=
    Polynomial.eval₂RingHom Polynomial.C (Polynomial.C μ + Polynomial.X)
  have hcomp : (paperCharpoly A).comp (Polynomial.C μ + Polynomial.X) = φ (paperCharpoly A) :=
    rfl
  rw [hcomp, paperCharpoly_def, paperCharpoly_def, RingHom.map_det φ]
  congr 1
  ext i j
  by_cases hij : i = j <;> simp [φ, hij, sub_sub]

private lemma coeff_iterate_derivative {R : Type*} [CommRing R] (j : ℕ) :
    ∀ (Q : Polynomial R) (m : ℕ),
      (Polynomial.derivative^[j] Q).coeff m =
        (((m + j).choose j * j.factorial : ℕ) : R) * Q.coeff (m + j) := by
  induction j with
  | zero =>
    intro Q m
    simp
  | succ j ih =>
    intro Q m
    rw [Function.iterate_succ_apply, ih (Polynomial.derivative Q) m,
      Polynomial.coeff_derivative]
    have hchoose : (m + j + 1) * (m + j).choose j = (m + (j + 1)).choose (j + 1) * (j + 1) := by
      have h := Nat.add_one_mul_choose_eq (m + j) j
      omega
    have hnat :
        (m + j).choose j * j.factorial * (m + j + 1) =
          (m + (j + 1)).choose (j + 1) * (j + 1).factorial := by
      calc (m + j).choose j * j.factorial * (m + j + 1)
          = ((m + j + 1) * (m + j).choose j) * j.factorial := by ring
        _ = ((m + (j + 1)).choose (j + 1) * (j + 1)) * j.factorial := by rw [hchoose]
        _ = (m + (j + 1)).choose (j + 1) * (j + 1).factorial := by
          rw [Nat.factorial_succ]; ring
    have hcast :
        (((m + j).choose j * j.factorial : ℕ) : R) * (((m + j : ℕ) : R) + 1) =
          (((m + (j + 1)).choose (j + 1) * (j + 1).factorial : ℕ) : R) := by
      rw [← Nat.cast_add_one, ← Nat.cast_mul, hnat]
    calc (((m + j).choose j * j.factorial : ℕ) : R) *
          (Q.coeff (m + j + 1) * (((m + j : ℕ) : R) + 1))
        = ((((m + j).choose j * j.factorial : ℕ) : R) * (((m + j : ℕ) : R) + 1)) *
            Q.coeff (m + (j + 1)) := by
          rw [Nat.add_assoc]; ring
      _ = (((m + (j + 1)).choose (j + 1) * (j + 1).factorial : ℕ) : R) *
            Q.coeff (m + (j + 1)) := by
          rw [hcast]

private lemma iterate_derivative_comp_C_add_X {R : Type*} [CommRing R] (j : ℕ)
    (P : Polynomial R) (μ : R) :
    Polynomial.derivative^[j] (P.comp (Polynomial.C μ + Polynomial.X)) =
      (Polynomial.derivative^[j] P).comp (Polynomial.C μ + Polynomial.X) := by
  induction j generalizing P with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
    congr 1
    rw [Polynomial.derivative_comp, map_add, Polynomial.derivative_C,
      Polynomial.derivative_X, zero_add, one_mul]

/-- Taylor coefficient formula for the `j`-th formal derivative of a polynomial `P : R[X]` at
`μ : R`. -/
theorem eval_iterate_derivative_eq_factorial_mul_coeff_comp
    {R : Type*} [CommRing R] (P : Polynomial R) (μ : R) (j : ℕ) :
    (Polynomial.derivative^[j] P).eval μ =
      (j.factorial : R) * (P.comp (Polynomial.C μ + Polynomial.X)).coeff j := by
  have h0 : (Polynomial.derivative^[j] (P.comp (Polynomial.C μ + Polynomial.X))).coeff 0 =
      (j.factorial : R) * (P.comp (Polynomial.C μ + Polynomial.X)).coeff j := by
    simpa using coeff_iterate_derivative j (P.comp (Polynomial.C μ + Polynomial.X)) 0
  rw [iterate_derivative_comp_C_add_X, Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
    add_zero] at h0
  exact h0

/-- **Proposition 3.1 (`main.tex:389–394`, higher Jacobi derivative formula).**
For any square matrix `A : Matrix (Fin n) (Fin n) R` over a commutative ring `R`, `μ : R`, and
`j ≤ n`, `P_A^{(j)}(μ) = (-1)^j j! tr(adj_j(A - μ I_n))`. -/
theorem eval_iterate_derivative_paperCharpoly
    {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (μ : R)
    {j : ℕ} (hj : j ≤ n) :
    (Polynomial.derivative^[j] (paperCharpoly A)).eval μ =
      (-1 : R) ^ j * (j.factorial : R) *
        (Matrix.lexCompoundAdjugate j hj (A - μ • 1)).trace := by
  rw [eval_iterate_derivative_eq_factorial_mul_coeff_comp,
    ← paperCharpoly_sub_smul_one, coeff_paperCharpoly_of_le hj]
  ring

/-- The trace of the first compound adjugate `adj_1(B)` agrees with the trace of the classical
adjugate `adj(B)`. -/
theorem trace_lexCompoundAdjugate_one_eq_trace_adjugate
    {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (B : Matrix (Fin n) (Fin n) R) :
    (Matrix.lexCompoundAdjugate 1 hn B).trace = B.adjugate.trace := by
  rw [← submatrix_lexCompoundAdjugate_one_eq_adjugate hn B]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
  exact ((finCongr (Nat.choose_one_right n).symm).sum_comp
    (fun i : Fin (n.choose 1) ↦ Matrix.lexCompoundAdjugate 1 hn B i i)).symm

/-- **Jacobi's derivative formula (`j = 1` case of Proposition 3.1, `main.tex:397`).**
For `1 ≤ n`, `P_A'(μ) = -tr(adj(A - μ I_n))`. -/
theorem eval_derivative_paperCharpoly
    {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) R) (μ : R) :
    (paperCharpoly A).derivative.eval μ = -(A - μ • 1).adjugate.trace := by
  have h := eval_iterate_derivative_paperCharpoly A μ hn
  rw [Function.iterate_one, pow_one, Nat.factorial_one, Nat.cast_one, mul_one,
    trace_lexCompoundAdjugate_one_eq_trace_adjugate hn] at h
  simpa using h

/-- For any square matrix `A` over a commutative ring `R` and `μ : R`, the root multiplicity
of `μ` in `paperCharpoly A` equals the trailing degree of `paperCharpoly (A - μ • 1)`. -/
theorem rootMultiplicity_paperCharpoly_eq_natTrailingDegree_sub
    {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (μ : R) :
    (paperCharpoly A).rootMultiplicity μ =
      (paperCharpoly (A - μ • 1)).natTrailingDegree := by
  rw [Polynomial.rootMultiplicity_eq_natTrailingDegree, add_comm Polynomial.X,
    ← paperCharpoly_sub_smul_one]

/-- Over a field `K`, `paperCharpoly B` is nonzero. -/
theorem paperCharpoly_ne_zero {K : Type*} [Field K] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) K) :
    paperCharpoly B ≠ 0 := by
  rw [paperCharpoly_eq_neg_one_pow_smul_charpoly, Polynomial.smul_eq_C_mul]
  exact mul_ne_zero
    (Polynomial.C_ne_zero.mpr (pow_ne_zero n (neg_ne_zero.mpr one_ne_zero)))
    (Matrix.charpoly_monic B).ne_zero

/-- **Simple-eigenvalue trace criterion (`main.tex:397`).**
Over a field `K` (`1 ≤ n`), an eigenvalue `μ` of `A` (`det(A - μ I_n) = 0`) is algebraically
simple (`rootMultiplicity μ (paperCharpoly A) = 1`) if and only if
`tr(adj(A - μ I_n)) ≠ 0`. -/
theorem rootMultiplicity_paperCharpoly_eq_one_iff_trace_adjugate_ne_zero
    {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) K) (μ : K)
    (hμ : (A - μ • (1 : Matrix (Fin n) (Fin n) K)).det = 0) :
    (paperCharpoly A).rootMultiplicity μ = 1 ↔ (A - μ • 1).adjugate.trace ≠ 0 := by
  let Q := paperCharpoly (A - μ • 1)
  have hQ0 : Q ≠ 0 := paperCharpoly_ne_zero (A - μ • 1)
  have hcoeff0 : Q.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, eval_paperCharpoly, zero_smul, sub_zero, hμ]
  have hcoeff1 : Q.coeff 1 = -(A - μ • 1).adjugate.trace := by
    rw [coeff_paperCharpoly_of_le hn (A - μ • 1), pow_one, neg_one_mul,
      trace_lexCompoundAdjugate_one_eq_trace_adjugate hn]
  rw [rootMultiplicity_paperCharpoly_eq_natTrailingDegree_sub]
  change Q.natTrailingDegree = 1 ↔ (A - μ • 1).adjugate.trace ≠ 0
  rw [← neg_ne_zero, ← hcoeff1]
  refine ⟨fun hdeg ↦ ?_, fun h1 ↦ ?_⟩
  · rw [← hdeg]
    exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr hQ0
  · have hle : Q.natTrailingDegree ≤ 1 := Polynomial.natTrailingDegree_le_of_ne_zero h1
    have hne0 : Q.natTrailingDegree ≠ 0 :=
      Polynomial.natTrailingDegree_ne_zero.mpr ⟨hQ0, hcoeff0⟩
    omega

/-- When the geometric multiplicity `k` of `μ` equals its algebraic multiplicity
`(paperCharpoly A).rootMultiplicity μ = k`, the trace of `adj_k(A - μ I_n)` is nonzero. -/
theorem trace_lexCompoundAdjugate_ne_zero_of_rootMultiplicity_eq
    {K : Type*} [Field K] {n k : ℕ} (hk : k ≤ n)
    (A : Matrix (Fin n) (Fin n) K) (μ : K)
    (halg : (paperCharpoly A).rootMultiplicity μ = k) :
    (Matrix.lexCompoundAdjugate k hk (A - μ • 1)).trace ≠ 0 := by
  have hQ0 : paperCharpoly (A - μ • 1) ≠ 0 := paperCharpoly_ne_zero (A - μ • 1)
  have hdeg : (paperCharpoly (A - μ • 1)).natTrailingDegree = k := by
    rwa [← rootMultiplicity_paperCharpoly_eq_natTrailingDegree_sub]
  have hcoeff : (paperCharpoly (A - μ • 1)).coeff k ≠ 0 := by
    rw [← hdeg]
    exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr hQ0
  rw [coeff_paperCharpoly_of_le hk (A - μ • 1)] at hcoeff
  exact right_ne_zero_of_mul hcoeff

/-- **Geometric multiplicity is at most algebraic multiplicity (`main.tex:403`).**
For any square matrix `A : Matrix (Fin n) (Fin n) K` over a field `K` and `μ : K`,
`finrank K (ker (A - μ • 1).mulVecLin) ≤ (paperCharpoly A).rootMultiplicity μ`. -/
theorem geom_multiplicity_le_rootMultiplicity
    {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (μ : K) :
    Module.finrank K (LinearMap.ker (A - μ • 1).mulVecLin) ≤
      (paperCharpoly A).rootMultiplicity μ := by
  set B := A - μ • (1 : Matrix (Fin n) (Fin n) K)
  set k := Module.finrank K (LinearMap.ker B.mulVecLin)
  have hsum := rank_add_nullity_eq B
  have hk : k ≤ n := by omega
  have hB_rank : B.rank = n - k := by omega
  rw [rootMultiplicity_paperCharpoly_eq_natTrailingDegree_sub]
  change k ≤ (paperCharpoly B).natTrailingDegree
  by_contra hlt
  push Not at hlt
  set d := (paperCharpoly B).natTrailingDegree
  have hdn : d ≤ n := by omega
  have hcoeff0 : (paperCharpoly B).coeff d = 0 := by
    rw [coeff_paperCharpoly_of_le hdn B,
      lexCompoundAdjugate_eq_zero_of_lt hk hdn hB_rank hlt, Matrix.trace_zero, mul_zero]
  exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr (paperCharpoly_ne_zero B) hcoeff0

/-! ## 3. Rank-One Factorization of the `k`-th Adjugate (Example 2.6 and Proposition 2.7) -/

/-- The canonical `n × n` diagonal matrix of rank `r`, with `1` in the first `r` diagonal entries
and `0` in the remaining `n - r` diagonal entries (Example 2.6, `main.tex:325–327`). -/
def canonicalRankDiag (K : Type*) [Zero K] [One K] (n r : ℕ) :
    Matrix (Fin n) (Fin n) K :=
  Matrix.diagonal fun i : Fin n ↦ if (i : ℕ) < r then 1 else 0

/-- Definitional formula for `canonicalRankDiag`. -/
theorem canonicalRankDiag_def (K : Type*) [Zero K] [One K] (n r : ℕ) :
    canonicalRankDiag K n r =
      Matrix.diagonal fun i : Fin n ↦ if (i : ℕ) < r then 1 else 0 := by
  rfl

@[simp]
theorem canonicalRankDiag_apply (K : Type*) [Zero K] [One K] (n r : ℕ) (i j : Fin n) :
    canonicalRankDiag K n r i j =
      if i = j then (if (i : ℕ) < r then 1 else 0) else 0 := by
  rw [canonicalRankDiag_def, Matrix.diagonal_apply]

@[simp]
theorem transpose_canonicalRankDiag (K : Type*) [Zero K] [One K] (n r : ℕ) :
    (canonicalRankDiag K n r)ᵀ = canonicalRankDiag K n r := by
  rw [canonicalRankDiag_def, Matrix.diagonal_transpose]

/-- The standard trailing `k`-element basis `e_{n-k+1}, ..., e_n` of
`ker (canonicalRankDiag K n (n - k))` (Example 2.6, `main.tex:326`). -/
def trailingStdBasis (K : Type*) [Zero K] [One K] {n k : ℕ} (hk : k ≤ n) (j : Fin k) :
    Fin n → K :=
  Pi.single ⟨n - k + j.1, by omega⟩ 1

/-- Definitional formula for `trailingStdBasis`. -/
theorem trailingStdBasis_def (K : Type*) [Zero K] [One K] {n k : ℕ} (hk : k ≤ n) (j : Fin k) :
    trailingStdBasis K hk j = Pi.single ⟨n - k + j.1, by omega⟩ 1 := by
  rfl

@[simp]
theorem trailingStdBasis_apply (K : Type*) [Zero K] [One K] {n k : ℕ} (hk : k ≤ n)
    (j : Fin k) (i : Fin n) :
    trailingStdBasis K hk j i =
      if i = ⟨n - k + j.1, by omega⟩ then 1 else 0 := by
  rw [trailingStdBasis_def, Pi.single_apply]

/-- Each vector `trailingStdBasis K hk j` lies in the kernel of
`canonicalRankDiag K n (n - k)`. -/
@[simp]
theorem canonicalRankDiag_mulVec_trailingStdBasis
    {K : Type*} [NonAssocSemiring K] {n k : ℕ} (hk : k ≤ n) (j : Fin k) :
    canonicalRankDiag K n (n - k) *ᵥ trailingStdBasis K hk j = 0 := by
  ext i
  rw [canonicalRankDiag_def, Matrix.mulVec_diagonal, trailingStdBasis_apply, Pi.zero_apply]
  by_cases hi : i = ⟨n - k + j.1, by omega⟩
  · subst hi
    simp
  · simp [hi]

/-- The Plücker coordinate vector of `trailingStdBasis R hk` is the standard basis vector at
the lexicographic index of the terminal `k`-subset `TauCeti.topBlock (Nat.sub_add_cancel hk)`. -/
theorem pluckerVec_trailingStdBasis {R : Type*} [CommRing R] {n k : ℕ} (hk : k ≤ n) :
    pluckerVec (trailingStdBasis R hk) =
      Pi.single
        (Set.powersetCard.lexFinChooseEquiv n k (TauCeti.topBlock (Nat.sub_add_cancel hk)))
        1 := by
  let s_top : Set.powersetCard (Fin n) k := TauCeti.topBlock (Nat.sub_add_cancel hk)
  let r_top : Fin (n.choose k) := Set.powersetCard.lexFinChooseEquiv n k s_top
  ext r
  rw [pluckerVec_apply, Pi.single_apply]
  split_ifs with hr
  · subst hr
    have hmat :
        (colMatrix (trailingStdBasis R hk)).submatrix
          (Set.powersetCard.lexOrderEmb n k r_top) _root_.id = 1 := by
      ext a j
      rw [Matrix.submatrix_apply, colMatrix_apply, id_eq, trailingStdBasis_apply,
        Matrix.one_apply]
      have ha : Set.powersetCard.lexOrderEmb n k r_top a = ⟨n - k + a.1, by omega⟩ := by
        apply Fin.ext
        rw [Set.powersetCard.lexOrderEmb_lexFinChooseEquiv]
        exact TauCeti.val_ofFinEmbEquiv_symm_topBlock (Nat.sub_add_cancel hk) a
      rw [ha]
      by_cases haj : a = j
      · subst haj; simp
      · have hne : (⟨n - k + a.1, by omega⟩ : Fin n) ≠ ⟨n - k + j.1, by omega⟩ := by
          intro h
          apply haj
          exact Fin.ext (by simpa using congrArg Fin.val h)
        simp [haj, hne]
    rw [hmat, Matrix.det_one]
  · let s := (Set.powersetCard.lexFinChooseEquiv n k).symm r
    have hs : s ≠ s_top :=
      fun h ↦ hr ((Set.powersetCard.lexFinChooseEquiv n k).symm_apply_eq.mp h)
    obtain ⟨i, his, hilt⟩ := TauCeti.exists_lt_of_ne_topBlock (Nat.sub_add_cancel hk) hs
    have his_range :
        i ∈ Set.range (s.val.orderEmbOfFin (Set.powersetCard.card_eq s)) := by
      rw [Finset.range_orderEmbOfFin]
      exact his
    rw [Set.powersetCard.orderEmbOfFin_lexFinChooseEquiv_symm] at his_range
    rcases his_range with ⟨a, rfl⟩
    refine Matrix.det_eq_zero_of_row_eq_zero a fun j ↦ ?_
    rw [Matrix.submatrix_apply, colMatrix_apply, id_eq, trailingStdBasis_apply,
      ite_eq_right_iff]
    intro hEq
    have hval := congrArg Fin.val hEq
    dsimp at hval
    omega

/-- **Example 2.6 (`main.tex:325–327`, canonical diagonal case of Proposition 2.7).**
For `B = canonicalRankDiag R n (n - k)` and `u = pluckerVec (trailingStdBasis R hk)`,
`adj_k(B) = u uᵀ`. -/
theorem lexCompoundAdjugate_canonicalRankDiag
    {R : Type*} [CommRing R] {n k : ℕ} (hk : k ≤ n) :
    Matrix.lexCompoundAdjugate k hk (canonicalRankDiag R n (n - k)) =
      Matrix.vecMulVec (pluckerVec (trailingStdBasis R hk))
        (pluckerVec (trailingStdBasis R hk)) := by
  let s_top : Set.powersetCard (Fin n) k := TauCeti.topBlock (Nat.sub_add_cancel hk)
  let r_top : Fin (n.choose k) := Set.powersetCard.lexFinChooseEquiv n k s_top
  rw [pluckerVec_trailingStdBasis hk]
  ext r c
  rw [Matrix.lexCompoundAdjugate_apply, Matrix.lexComplCompound_apply,
    Matrix.vecMulVec_apply, Pi.single_apply, Pi.single_apply]
  let s_r := (Set.powersetCard.lexFinChooseEquiv n k).symm r
  let s_c := (Set.powersetCard.lexFinChooseEquiv n k).symm c
  have hcard_r : s_r.valᶜ.card = n - k := by
    rw [Finset.card_compl, Fintype.card_fin, Set.powersetCard.card_eq]
  have hcard_c : s_c.valᶜ.card = n - k := by
    rw [Finset.card_compl, Fintype.card_fin, Set.powersetCard.card_eq]
  have hcard_top : s_top.valᶜ.card = n - k := by
    rw [Finset.card_compl, Fintype.card_fin, Set.powersetCard.card_eq]
  split_ifs with hr hc
  · subst hr hc
    rw [mul_one]
    have hsr_eq : s_r = s_top := (Set.powersetCard.lexFinChooseEquiv n k).symm_apply_apply s_top
    have hsub_one :
        ((canonicalRankDiag R n (n - k)).submatrix
          (s_r.valᶜ.orderEmbOfFin hcard_r) (s_r.valᶜ.orderEmbOfFin hcard_r)) = 1 := by
      ext a b
      rw [Matrix.submatrix_apply, canonicalRankDiag_apply, Matrix.one_apply]
      by_cases hab : a = b
      · subst hab
        have hmem_sr : s_r.valᶜ.orderEmbOfFin hcard_r a ∈ s_r.valᶜ :=
          Finset.orderEmbOfFin_mem s_r.valᶜ hcard_r a
        have hcompl_eq : s_r.valᶜ = s_top.valᶜ :=
          congrArg (fun t : Set.powersetCard (Fin n) k ↦ t.valᶜ) hsr_eq
        have hmem : s_r.valᶜ.orderEmbOfFin hcard_r a ∈ s_top.valᶜ :=
          hcompl_eq ▸ hmem_sr
        have hlt : ((s_r.valᶜ.orderEmbOfFin hcard_r a : Fin n) : ℕ) < n - k := by
          have hnot : (s_r.valᶜ.orderEmbOfFin hcard_r a : Fin n) ∉ s_top :=
            Finset.mem_compl.mp hmem
          rw [TauCeti.mem_topBlock (Nat.sub_add_cancel hk)] at hnot
          omega
        simp [hlt]
      · have hne : s_r.valᶜ.orderEmbOfFin hcard_r a ≠ s_r.valᶜ.orderEmbOfFin hcard_r b :=
          fun h ↦ hab ((s_r.valᶜ.orderEmbOfFin hcard_r).injective h)
        simp [hab, hne]
    rw [hsub_one, Matrix.det_one, mul_one]
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  · rw [mul_zero]
    have hsc_ne : s_c ≠ s_top :=
      fun h ↦ hc ((Set.powersetCard.lexFinChooseEquiv n k).symm_apply_eq.mp h)
    have hnot_sub : ¬ (s_c.valᶜ ⊆ s_top.valᶜ) := fun hsub ↦ by
      have hEq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard_c, hcard_top])
      apply hsc_ne
      ext x
      have hx := Finset.ext_iff.mp hEq x
      simpa [Finset.mem_compl] using hx.not
    obtain ⟨j₀, hj₀_in, hj₀_out⟩ := Finset.not_subset.mp hnot_sub
    have hj₀_ge : n - k ≤ (j₀ : ℕ) := by
      have hj₀_top : j₀ ∈ s_top := Finset.notMem_compl.mp hj₀_out
      rwa [TauCeti.mem_topBlock (Nat.sub_add_cancel hk)] at hj₀_top
    have hj₀_range : j₀ ∈ Set.range (s_c.valᶜ.orderEmbOfFin hcard_c) := by
      rwa [Finset.range_orderEmbOfFin]
    rcases hj₀_range with ⟨a, ha⟩
    have hdet0 :
        ((canonicalRankDiag R n (n - k)).submatrix
          (s_c.valᶜ.orderEmbOfFin hcard_c) (s_r.valᶜ.orderEmbOfFin hcard_r)).det = 0 := by
      refine Matrix.det_eq_zero_of_row_eq_zero a fun b ↦ ?_
      rw [Matrix.submatrix_apply, canonicalRankDiag_apply, ha]
      by_cases hij : j₀ = s_r.valᶜ.orderEmbOfFin hcard_r b
      · rw [← hij]
        have hnot : ¬ ((j₀ : ℕ) < n - k) := by omega
        simp [hnot]
      · simp [hij]
    dsimp only [s_r, s_c] at hdet0
    rw [hdet0, mul_zero, zero_mul]
  · rw [zero_mul]
    have hsr_ne : s_r ≠ s_top :=
      fun h ↦ hr ((Set.powersetCard.lexFinChooseEquiv n k).symm_apply_eq.mp h)
    have hnot_sub : ¬ (s_r.valᶜ ⊆ s_top.valᶜ) := fun hsub ↦ by
      have hEq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard_r, hcard_top])
      apply hsr_ne
      ext x
      have hx := Finset.ext_iff.mp hEq x
      simpa [Finset.mem_compl] using hx.not
    obtain ⟨i₀, hi₀_in, hi₀_out⟩ := Finset.not_subset.mp hnot_sub
    have hi₀_ge : n - k ≤ (i₀ : ℕ) := by
      have hi₀_top : i₀ ∈ s_top := Finset.notMem_compl.mp hi₀_out
      rwa [TauCeti.mem_topBlock (Nat.sub_add_cancel hk)] at hi₀_top
    have hi₀_range : i₀ ∈ Set.range (s_r.valᶜ.orderEmbOfFin hcard_r) := by
      rwa [Finset.range_orderEmbOfFin]
    rcases hi₀_range with ⟨b, hb⟩
    have hdet0 :
        ((canonicalRankDiag R n (n - k)).submatrix
          (s_c.valᶜ.orderEmbOfFin hcard_c) (s_r.valᶜ.orderEmbOfFin hcard_r)).det = 0 := by
      refine Matrix.det_eq_zero_of_column_eq_zero b fun a ↦ ?_
      rw [Matrix.submatrix_apply, canonicalRankDiag_apply, hb]
      by_cases hij : s_c.valᶜ.orderEmbOfFin hcard_c a = i₀
      · rw [hij]
        have hnot : ¬ ((i₀ : ℕ) < n - k) := by omega
        simp [hnot]
      · simp [hij]
    dsimp only [s_r, s_c] at hdet0
    rw [hdet0, mul_zero, zero_mul]
  · rw [zero_mul]
    have hsr_ne : s_r ≠ s_top :=
      fun h ↦ hr ((Set.powersetCard.lexFinChooseEquiv n k).symm_apply_eq.mp h)
    have hnot_sub : ¬ (s_r.valᶜ ⊆ s_top.valᶜ) := fun hsub ↦ by
      have hEq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard_r, hcard_top])
      apply hsr_ne
      ext x
      have hx := Finset.ext_iff.mp hEq x
      simpa [Finset.mem_compl] using hx.not
    obtain ⟨i₀, hi₀_in, hi₀_out⟩ := Finset.not_subset.mp hnot_sub
    have hi₀_ge : n - k ≤ (i₀ : ℕ) := by
      have hi₀_top : i₀ ∈ s_top := Finset.notMem_compl.mp hi₀_out
      rwa [TauCeti.mem_topBlock (Nat.sub_add_cancel hk)] at hi₀_top
    have hi₀_range : i₀ ∈ Set.range (s_r.valᶜ.orderEmbOfFin hcard_r) := by
      rwa [Finset.range_orderEmbOfFin]
    rcases hi₀_range with ⟨b, hb⟩
    have hdet0 :
        ((canonicalRankDiag R n (n - k)).submatrix
          (s_c.valᶜ.orderEmbOfFin hcard_c) (s_r.valᶜ.orderEmbOfFin hcard_r)).det = 0 := by
      refine Matrix.det_eq_zero_of_column_eq_zero b fun a ↦ ?_
      rw [Matrix.submatrix_apply, canonicalRankDiag_apply, hb]
      by_cases hij : s_c.valᶜ.orderEmbOfFin hcard_c a = i₀
      · rw [hij]
        have hnot : ¬ ((i₀ : ℕ) < n - k) := by omega
        simp [hnot]
      · simp [hij]
    dsimp only [s_r, s_c] at hdet0
    rw [hdet0, mul_zero, zero_mul]

/-- **Equivalence reduction to `canonicalRankDiag` (Proposition 2.7 proof, `main.tex:338–342`).**
For any `A : Matrix (Fin n) (Fin n) K` over a field `K` with `A.rank = n - k` (`k ≤ n`) and
any basis `b_ker` of `ker A.mulVecLin`, there exist invertible matrices
`P, Q : (Matrix (Fin n) (Fin n) K)ˣ` such that `A = P * canonicalRankDiag K n (n - k) * Q` and
`(↑Q⁻¹ : Matrix (Fin n) (Fin n) K) *ᵥ trailingStdBasis K hk j = b_ker j` for all `j : Fin k`. -/
theorem exists_units_mul_canonicalRankDiag_mul_units
    {K : Type*} [Field K] {n k : ℕ} (hk : k ≤ n)
    (A : Matrix (Fin n) (Fin n) K) (hA : A.rank = n - k)
    (b_ker : Module.Basis (Fin k) K (LinearMap.ker A.mulVecLin)) :
    ∃ P Q : (Matrix (Fin n) (Fin n) K)ˣ,
      A = (P : Matrix (Fin n) (Fin n) K) * canonicalRankDiag K n (n - k) *
        (Q : Matrix (Fin n) (Fin n) K) ∧
      ∀ j : Fin k,
        (↑Q⁻¹ : Matrix (Fin n) (Fin n) K) *ᵥ trailingStdBasis K hk j =
          (b_ker j : Fin n → K) := by
  obtain ⟨C, hC_left⟩ := Submodule.exists_isCompl (LinearMap.ker A.mulVecLin)
  have hC : IsCompl C (LinearMap.ker A.mulVecLin) := hC_left.symm
  have hfin_ker : Module.finrank K (LinearMap.ker A.mulVecLin) = k := by
    rw [Module.finrank_eq_card_basis b_ker, Fintype.card_fin]
  have hfin_C : Module.finrank K C = n - k := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hC
    rw [Module.finrank_fin_fun, hfin_ker] at hsum
    omega
  let b_C : Module.Basis (Fin (n - k)) K C := (Module.finBasis K C).reindex (finCongr hfin_C)
  let e_idx : Fin (n - k) ⊕ Fin k ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hk))
  let b_dom : Module.Basis (Fin n) K (Fin n → K) :=
    ((b_C.prod b_ker).map
      (Submodule.prodEquivOfIsCompl C (LinearMap.ker A.mulVecLin) hC)).reindex e_idx
  let f_C : C →ₗ[K] LinearMap.range A.mulVecLin := A.mulVecLin.rangeRestrict.comp C.subtype
  have hf_C_inj : Function.Injective f_C := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    have hx_ker : (x : Fin n → K) ∈ LinearMap.ker A.mulVecLin :=
      congrArg Subtype.val hx
    have hx_bot : (x : Fin n → K) ∈ (⊥ : Submodule K (Fin n → K)) := by
      rw [← hC.inf_eq_bot]
      exact ⟨x.2, hx_ker⟩
    exact Subtype.ext ((Submodule.mem_bot K).mp hx_bot)
  have hfin_eq : Module.finrank K C = Module.finrank K (LinearMap.range A.mulVecLin) := by
    rw [hfin_C, ← Matrix.rank, hA]
  let e_im : C ≃ₗ[K] LinearMap.range A.mulVecLin :=
    LinearEquiv.ofBijective f_C
      ⟨hf_C_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hf_C_inj⟩
  let b_im : Module.Basis (Fin (n - k)) K (LinearMap.range A.mulVecLin) := b_C.map e_im
  obtain ⟨D, hD⟩ := Submodule.exists_isCompl (LinearMap.range A.mulVecLin)
  have hfin_D : Module.finrank K D = k := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hD
    rw [Module.finrank_fin_fun, ← Matrix.rank, hA] at hsum
    omega
  let b_D : Module.Basis (Fin k) K D := (Module.finBasis K D).reindex (finCongr hfin_D)
  let b_cod : Module.Basis (Fin n) K (Fin n → K) :=
    ((b_im.prod b_D).map
      (Submodule.prodEquivOfIsCompl (LinearMap.range A.mulVecLin) D hD)).reindex e_idx
  let std : Module.Basis (Fin n) K (Fin n → K) := Pi.basisFun K (Fin n)
  let P : (Matrix (Fin n) (Fin n) K)ˣ :=
    ⟨std.toMatrix b_cod, b_cod.toMatrix std,
      std.toMatrix_mul_toMatrix_flip b_cod, b_cod.toMatrix_mul_toMatrix_flip std⟩
  let Q_inv : (Matrix (Fin n) (Fin n) K)ˣ :=
    ⟨std.toMatrix b_dom, b_dom.toMatrix std,
      std.toMatrix_mul_toMatrix_flip b_dom, b_dom.toMatrix_mul_toMatrix_flip std⟩
  let Q : (Matrix (Fin n) (Fin n) K)ˣ := Q_inv⁻¹
  have hQ_inv : (↑Q⁻¹ : Matrix (Fin n) (Fin n) K) = std.toMatrix b_dom := by
    simp [Q, Q_inv]
  have hP : (P : Matrix (Fin n) (Fin n) K) = std.toMatrix b_cod := rfl
  have hstd_toMatrix (b : Module.Basis (Fin n) K (Fin n → K)) (i l : Fin n) :
      std.toMatrix b i l = b l i := by
    rw [Module.Basis.toMatrix_apply, Pi.basisFun_repr]
  refine ⟨P, Q, ?_, fun j ↦ ?_⟩
  · have hAQ :
        A * (↑Q⁻¹ : Matrix (Fin n) (Fin n) K) =
          (P : Matrix (Fin n) (Fin n) K) * canonicalRankDiag K n (n - k) := by
      ext i l
      rw [hQ_inv, hP, canonicalRankDiag_def, Matrix.mul_diagonal]
      have hl_col : (A * std.toMatrix b_dom) i l = (A *ᵥ b_dom l) i := by
        simp only [Matrix.mul_apply, hstd_toMatrix, Matrix.mulVec, dotProduct]
      rw [hl_col, hstd_toMatrix]
      obtain ⟨s, rfl⟩ := e_idx.surjective l
      cases s with
      | inl a =>
        have ha_lt : ((e_idx (Sum.inl a) : Fin n) : ℕ) < n - k := by
          dsimp [e_idx]
          simp
        have hdom_a : b_dom (e_idx (Sum.inl a)) = (b_C a : Fin n → K) := by
          simp [b_dom]
        have hcod_a : b_cod (e_idx (Sum.inl a)) = A *ᵥ (b_C a : Fin n → K) := by
          simp [b_cod, b_im, e_im, f_C]
        simp [ha_lt, hdom_a, hcod_a]
      | inr j =>
        have hj_ge : ¬ (((e_idx (Sum.inr j) : Fin n) : ℕ) < n - k) := by
          dsimp [e_idx]
          simp
        have hdom_j : b_dom (e_idx (Sum.inr j)) = (b_ker j : Fin n → K) := by
          simp [b_dom]
        have hker_j : A *ᵥ (b_ker j : Fin n → K) = 0 := (b_ker j).2
        simp [hj_ge, hdom_j, hker_j]
    calc A = A * ((↑Q⁻¹ : Matrix (Fin n) (Fin n) K) * (Q : Matrix (Fin n) (Fin n) K)) := by
          rw [Units.inv_mul, Matrix.mul_one]
      _ = (A * (↑Q⁻¹ : Matrix (Fin n) (Fin n) K)) * (Q : Matrix (Fin n) (Fin n) K) := by
          rw [Matrix.mul_assoc]
      _ = (P : Matrix (Fin n) (Fin n) K) * canonicalRankDiag K n (n - k) *
            (Q : Matrix (Fin n) (Fin n) K) := by
          rw [hAQ]
  · ext i
    rw [hQ_inv, trailingStdBasis_def, Matrix.mulVec, dotProduct]
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, hstd_toMatrix]
    have hidx : (⟨n - k + j.1, by omega⟩ : Fin n) = e_idx (Sum.inr j) := by
      ext
      dsimp [e_idx]
    rw [hidx]
    simp [b_dom]

/-- For an invertible matrix `U : (Matrix (Fin n) (Fin n) R)ˣ`, the `k`-th compound adjugate
is `(det U) • C_k(U⁻¹)`. -/
theorem lexCompoundAdjugate_unit {R : Type*} [CommRing R] {n k : ℕ} (hk : k ≤ n)
    (U : (Matrix (Fin n) (Fin n) R)ˣ) :
    Matrix.lexCompoundAdjugate k hk (U : Matrix (Fin n) (Fin n) R) =
      (U : Matrix (Fin n) (Fin n) R).det •
        Matrix.lexCompound k (↑U⁻¹ : Matrix (Fin n) (Fin n) R) := by
  calc Matrix.lexCompoundAdjugate k hk (U : Matrix (Fin n) (Fin n) R)
      = 1 * Matrix.lexCompoundAdjugate k hk (U : Matrix (Fin n) (Fin n) R) := by
        rw [Matrix.one_mul]
    _ = (Matrix.lexCompound k (↑U⁻¹ : Matrix (Fin n) (Fin n) R) *
          Matrix.lexCompound k (U : Matrix (Fin n) (Fin n) R)) *
          Matrix.lexCompoundAdjugate k hk (U : Matrix (Fin n) (Fin n) R) := by
        rw [← Matrix.lexCompound_mul, Units.inv_mul, Matrix.lexCompound_one]
    _ = Matrix.lexCompound k (↑U⁻¹ : Matrix (Fin n) (Fin n) R) *
          (Matrix.lexCompound k (U : Matrix (Fin n) (Fin n) R) *
            Matrix.lexCompoundAdjugate k hk (U : Matrix (Fin n) (Fin n) R)) := by
        rw [Matrix.mul_assoc]
    _ = (U : Matrix (Fin n) (Fin n) R).det •
          Matrix.lexCompound k (↑U⁻¹ : Matrix (Fin n) (Fin n) R) := by
        rw [Matrix.lexCompound_mul_lexCompoundAdjugate, Matrix.mul_smul, Matrix.mul_one]

private lemma mul_vecMulVec_mul {R l m n p : Type*} [CommRing R] [Fintype m] [Fintype n]
    (M : Matrix l m R) (N : Matrix n p R) (x : m → R) (y : n → R) :
    M * Matrix.vecMulVec x y * N = Matrix.vecMulVec (M *ᵥ x) (Nᵀ *ᵥ y) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  ring

private noncomputable def basisFinOfLinearIndependent {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {k : ℕ}
    {w : Fin k → V} (hw : LinearIndependent K w)
    (hcard : Fintype.card (Fin k) = Module.finrank K V) :
    Module.Basis (Fin k) K V :=
  if hk : 0 < k then
    let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    basisOfLinearIndependentOfCardEqFinrank hw hcard
  else
    (Module.finBasis K V).reindex (finCongr (by rw [← hcard, Fintype.card_fin]))

@[simp]
private lemma basisFinOfLinearIndependent_apply {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {k : ℕ}
    {w : Fin k → V} (hw : LinearIndependent K w)
    (hcard : Fintype.card (Fin k) = Module.finrank K V) (i : Fin k) :
    basisFinOfLinearIndependent hw hcard i = w i := by
  have hk : 0 < k := Nat.zero_lt_of_lt i.2
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  simp [basisFinOfLinearIndependent, hk, coe_basisOfLinearIndependentOfCardEqFinrank]

/-- **Proposition 2.7, arbitrary-basis form (`main.tex:331–348`).**
Let `A : Matrix (Fin n) (Fin n) K` over a field `K` have `rank A = n - k` (`k ≤ n`). For any
basis `b_right` of `ker A.mulVecLin` and any basis `b_left` of `ker Aᵀ.mulVecLin`, there exists
a nonzero scalar `c : K` (`c ≠ 0`) such that
`adj_k(A) = c • c_k(b_right) c_k(b_left)ᵀ`. -/
theorem exists_lexCompoundAdjugate_eq_vecMulVec_pluckerVec
    {K : Type*} [Field K] {n k : ℕ} (hk : k ≤ n)
    (A : Matrix (Fin n) (Fin n) K) (hA : A.rank = n - k)
    (b_right : Module.Basis (Fin k) K (LinearMap.ker A.mulVecLin))
    (b_left : Module.Basis (Fin k) K (LinearMap.ker Aᵀ.mulVecLin)) :
    ∃ c : K, c ≠ 0 ∧
      Matrix.lexCompoundAdjugate k hk A =
        c • Matrix.vecMulVec (pluckerVec fun j ↦ (b_right j : Fin n → K))
          (pluckerVec fun j ↦ (b_left j : Fin n → K)) := by
  obtain ⟨P, Q, hAPQ, hQ_basis⟩ := exists_units_mul_canonicalRankDiag_mul_units hk A hA b_right
  let B := canonicalRankDiag K n (n - k)
  let w₀_vec : Fin k → (Fin n → K) :=
    fun j ↦ (↑P⁻¹ : Matrix (Fin n) (Fin n) K)ᵀ *ᵥ trailingStdBasis K hk j
  have hw₀_ker (j : Fin k) : w₀_vec j ∈ LinearMap.ker Aᵀ.mulVecLin := by
    change Aᵀ *ᵥ w₀_vec j = 0
    have hAT : Aᵀ = (Q : Matrix (Fin n) (Fin n) K)ᵀ * (B * (P : Matrix (Fin n) (Fin n) K)ᵀ) := by
      rw [hAPQ, Matrix.transpose_mul, Matrix.transpose_mul, transpose_canonicalRankDiag]
    have hP_cancel :
        (P : Matrix (Fin n) (Fin n) K)ᵀ * (↑P⁻¹ : Matrix (Fin n) (Fin n) K)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
    dsimp [w₀_vec]
    rw [hAT, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec (trailingStdBasis K hk j), hP_cancel, Matrix.one_mulVec,
      canonicalRankDiag_mulVec_trailingStdBasis, Matrix.mulVec_zero]
  have hw₀_plucker_ne : pluckerVec w₀_vec ≠ 0 := by
    have hpl : pluckerVec w₀_vec =
        Matrix.lexCompound k (↑P⁻¹ : Matrix (Fin n) (Fin n) K)ᵀ *ᵥ
          pluckerVec (trailingStdBasis K hk) :=
      (lexCompound_mulVec_pluckerVec (↑P⁻¹ : Matrix (Fin n) (Fin n) K)ᵀ
        (trailingStdBasis K hk)).symm
    intro h0
    have hmul :
        Matrix.lexCompound k (P : Matrix (Fin n) (Fin n) K)ᵀ *ᵥ pluckerVec w₀_vec =
          pluckerVec (trailingStdBasis K hk) := by
      rw [hpl, Matrix.mulVec_mulVec, ← Matrix.lexCompound_mul, ← Matrix.transpose_mul,
        Units.inv_mul, Matrix.transpose_one, Matrix.lexCompound_one, Matrix.one_mulVec]
    rw [h0, Matrix.mulVec_zero] at hmul
    have h1 := congrFun hmul.symm
      (Set.powersetCard.lexFinChooseEquiv n k (TauCeti.topBlock (Nat.sub_add_cancel hk)))
    rw [pluckerVec_trailingStdBasis hk, Pi.single_eq_same] at h1
    exact one_ne_zero h1
  have hw₀_li_ambient : LinearIndependent K w₀_vec :=
    (pluckerVec_ne_zero_iff_linearIndependent w₀_vec).mp hw₀_plucker_ne
  let w₀_sub : Fin k → LinearMap.ker Aᵀ.mulVecLin := fun j ↦ ⟨w₀_vec j, hw₀_ker j⟩
  have hw₀_li : LinearIndependent K w₀_sub := by
    have hcomp : (LinearMap.ker Aᵀ.mulVecLin).subtype ∘ w₀_sub = w₀_vec := rfl
    exact LinearIndependent.of_comp (LinearMap.ker Aᵀ.mulVecLin).subtype
      (by rwa [hcomp])
  have hfin_left :
      Fintype.card (Fin k) = Module.finrank K (LinearMap.ker Aᵀ.mulVecLin) := by
    rw [Module.finrank_eq_card_basis b_left]
  let b_left₀ : Module.Basis (Fin k) K (LinearMap.ker Aᵀ.mulVecLin) :=
    basisFinOfLinearIndependent hw₀_li hfin_left
  have hb_left₀_coe : (fun j ↦ (b_left₀ j : Fin n → K)) = w₀_vec := by
    ext j i
    simp [b_left₀, w₀_sub]
  have hbasis_scale :
      pluckerVec w₀_vec =
        (b_left.det b_left₀) • pluckerVec (fun j ↦ (b_left j : Fin n → K)) := by
    rw [← hb_left₀_coe]
    exact pluckerVec_basis_eq_det_smul b_left b_left₀
  have hdet_b_ne : b_left.det b_left₀ ≠ 0 :=
    (b_left.isUnit_det b_left₀).ne_zero
  have hdet_P_ne : (P : Matrix (Fin n) (Fin n) K).det ≠ 0 :=
    (Matrix.isUnit_iff_isUnit_det (P : Matrix (Fin n) (Fin n) K)).mp P.isUnit |>.ne_zero
  have hdet_Q_ne : (Q : Matrix (Fin n) (Fin n) K).det ≠ 0 :=
    (Matrix.isUnit_iff_isUnit_det (Q : Matrix (Fin n) (Fin n) K)).mp Q.isUnit |>.ne_zero
  let c : K :=
    (Q : Matrix (Fin n) (Fin n) K).det * (P : Matrix (Fin n) (Fin n) K).det *
      b_left.det b_left₀
  have hc_ne : c ≠ 0 := mul_ne_zero (mul_ne_zero hdet_Q_ne hdet_P_ne) hdet_b_ne
  refine ⟨c, hc_ne, ?_⟩
  have hQ_fun :
      (fun j ↦ (↑Q⁻¹ : Matrix (Fin n) (Fin n) K) *ᵥ trailingStdBasis K hk j) =
        (fun j ↦ (b_right j : Fin n → K)) :=
    funext hQ_basis
  have hadj :
      Matrix.lexCompoundAdjugate k hk A =
        ((Q : Matrix (Fin n) (Fin n) K).det * (P : Matrix (Fin n) (Fin n) K).det) •
          Matrix.vecMulVec (pluckerVec fun j ↦ (b_right j : Fin n → K))
            (pluckerVec w₀_vec) := by
    calc Matrix.lexCompoundAdjugate k hk A
        = Matrix.lexCompoundAdjugate k hk (Q : Matrix (Fin n) (Fin n) K) *
            Matrix.lexCompoundAdjugate k hk B *
            Matrix.lexCompoundAdjugate k hk (P : Matrix (Fin n) (Fin n) K) := by
          rw [hAPQ, lexCompoundAdjugate_mul_distrib, lexCompoundAdjugate_mul_distrib,
            Matrix.mul_assoc]
      _ = ((Q : Matrix (Fin n) (Fin n) K).det * (P : Matrix (Fin n) (Fin n) K).det) •
            (Matrix.lexCompound k (↑Q⁻¹ : Matrix (Fin n) (Fin n) K) *
              Matrix.vecMulVec (pluckerVec (trailingStdBasis K hk))
                (pluckerVec (trailingStdBasis K hk)) *
              Matrix.lexCompound k (↑P⁻¹ : Matrix (Fin n) (Fin n) K)) := by
          rw [lexCompoundAdjugate_unit hk Q, lexCompoundAdjugate_unit hk P,
            lexCompoundAdjugate_canonicalRankDiag hk]
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
            mul_comm (P : Matrix (Fin n) (Fin n) K).det]
      _ = ((Q : Matrix (Fin n) (Fin n) K).det * (P : Matrix (Fin n) (Fin n) K).det) •
            Matrix.vecMulVec (pluckerVec fun j ↦ (b_right j : Fin n → K))
              (pluckerVec w₀_vec) := by
          rw [mul_vecMulVec_mul, lexCompound_mulVec_pluckerVec,
            ← Matrix.lexCompound_transpose, lexCompound_mulVec_pluckerVec, hQ_fun]
  rw [hadj, hbasis_scale]
  ext r s
  simp only [c, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Proposition 2.7, existential form (`main.tex:331–333`).**
If `A : Matrix (Fin n) (Fin n) K` over a field `K` has `rank A = n - k` (`1 ≤ k`, `k ≤ n`),
then there exist bases `b_right` of `ker A.mulVecLin` and `b_left` of `ker Aᵀ.mulVecLin`
whose Plücker vectors `u = pluckerVec b_right` and `v = pluckerVec b_left` are nonzero and
satisfy `adj_k(A) = u vᵀ`. -/
theorem lexCompoundAdjugate_eq_vecMulVec_wedges
    {K : Type*} [Field K] {n k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n)
    (A : Matrix (Fin n) (Fin n) K) (hA : A.rank = n - k) :
    ∃ (b_right : Module.Basis (Fin k) K (LinearMap.ker A.mulVecLin))
      (b_left : Module.Basis (Fin k) K (LinearMap.ker Aᵀ.mulVecLin)),
      pluckerVec (fun j ↦ (b_right j : Fin n → K)) ≠ 0 ∧
      pluckerVec (fun j ↦ (b_left j : Fin n → K)) ≠ 0 ∧
      Matrix.lexCompoundAdjugate k hk A =
        Matrix.vecMulVec (pluckerVec fun j ↦ (b_right j : Fin n → K))
          (pluckerVec fun j ↦ (b_left j : Fin n → K)) := by
  have hfin_right : Module.finrank K (LinearMap.ker A.mulVecLin) = k := by
    have h := rank_add_nullity_eq A
    omega
  have hfin_left : Module.finrank K (LinearMap.ker Aᵀ.mulVecLin) = k := by
    have h := rank_add_nullity_eq Aᵀ
    rw [Matrix.rank_transpose] at h
    omega
  let b_right : Module.Basis (Fin k) K (LinearMap.ker A.mulVecLin) :=
    (Module.finBasis K (LinearMap.ker A.mulVecLin)).reindex (finCongr hfin_right)
  let b_left₀ : Module.Basis (Fin k) K (LinearMap.ker Aᵀ.mulVecLin) :=
    (Module.finBasis K (LinearMap.ker Aᵀ.mulVecLin)).reindex (finCongr hfin_left)
  obtain ⟨c, hc, hadj⟩ :=
    exists_lexCompoundAdjugate_eq_vecMulVec_pluckerVec hk A hA b_right b_left₀
  let j₀ : Fin k := ⟨0, hk1⟩
  let u_c : Fin k → Kˣ := fun j ↦ if j = j₀ then Units.mk0 c hc else 1
  let b_left : Module.Basis (Fin k) K (LinearMap.ker Aᵀ.mulVecLin) :=
    b_left₀.unitsSMul u_c
  have hscale :
      pluckerVec (fun j ↦ (b_left j : Fin n → K)) =
        c • pluckerVec (fun j ↦ (b_left₀ j : Fin n → K)) := by
    have hdet : b_left₀.det b_left = c := by
      rw [Module.Basis.det_apply]
      have hmat :
          b_left₀.toMatrix b_left =
            Matrix.diagonal fun j : Fin k ↦ ((u_c j : Kˣ) : K) := by
        ext i j
        rw [Module.Basis.toMatrix_apply, Module.Basis.unitsSMul_apply, Units.smul_def,
          LinearEquiv.map_smul, b_left₀.repr_self, Finsupp.smul_single,
          smul_eq_mul, mul_one, Matrix.diagonal_apply, Finsupp.single_apply]
        by_cases hij : i = j
        · subst hij; simp
        · have hji : j ≠ i := Ne.symm hij
          simp [hij, hji]
      rw [hmat, Matrix.det_diagonal]
      rw [Finset.prod_eq_single j₀]
      · simp [u_c]
      · intro j _ hj
        simp [u_c, hj]
      · intro h
        exact False.elim (h (Finset.mem_univ j₀))
    rw [pluckerVec_basis_eq_det_smul b_left₀ b_left, hdet]
  have hu_ne : pluckerVec (fun j ↦ (b_right j : Fin n → K)) ≠ 0 := by
    rw [pluckerVec_ne_zero_iff_linearIndependent]
    exact b_right.linearIndependent.map' (LinearMap.ker A.mulVecLin).subtype
      (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have hv_ne : pluckerVec (fun j ↦ (b_left j : Fin n → K)) ≠ 0 := by
    rw [pluckerVec_ne_zero_iff_linearIndependent]
    exact b_left.linearIndependent.map' (LinearMap.ker Aᵀ.mulVecLin).subtype
      (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  refine ⟨b_right, b_left, hu_ne, hv_ne, ?_⟩
  rw [hadj, hscale]
  ext r s
  simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The lexicographic coordinate image of `⋀[R]^k U` inside `Fin (n.choose k) → R` for a
submodule `U ≤ Fin n → R` (`main.tex:228–233, 331–333`). -/
noncomputable def exteriorPowerCoordsSubmodule {R : Type*} [CommRing R] {n : ℕ} (k : ℕ)
    (U : Submodule R (Fin n → R)) : Submodule R (Fin (n.choose k) → R) :=
  (LinearMap.range (exteriorPower.map k U.subtype)).map (lexPiEquiv R n k).toLinearMap

/-- Definitional formula for `exteriorPowerCoordsSubmodule`. -/
theorem exteriorPowerCoordsSubmodule_def {R : Type*} [CommRing R] {n : ℕ} (k : ℕ)
    (U : Submodule R (Fin n → R)) :
    exteriorPowerCoordsSubmodule k U =
      (LinearMap.range (exteriorPower.map k U.subtype)).map (lexPiEquiv R n k).toLinearMap := by
  rfl

/-- Membership in `exteriorPowerCoordsSubmodule k U` is equivalent to being the lexicographic
Plücker coordinate vector of an element of `⋀[R]^k U`. -/
@[simp]
theorem mem_exteriorPowerCoordsSubmodule {R : Type*} [CommRing R] {n : ℕ} (k : ℕ)
    (U : Submodule R (Fin n → R)) (v : Fin (n.choose k) → R) :
    v ∈ exteriorPowerCoordsSubmodule k U ↔
      ∃ z : ⋀[R]^k U, lexPiEquiv R n k (exteriorPower.map k U.subtype z) = v := by
  simp only [exteriorPowerCoordsSubmodule_def, Submodule.mem_map, LinearMap.mem_range,
    LinearEquiv.coe_coe]
  exact ⟨fun ⟨_, ⟨z, rfl⟩, hv⟩ ↦ ⟨z, hv⟩, fun ⟨z, hv⟩ ↦ ⟨_, ⟨z, rfl⟩, hv⟩⟩

/-- For any `k`-tuple `x : Fin k → U`, its Plücker coordinate vector
`pluckerVec (fun j ↦ (x j : Fin n → R))` lies in `exteriorPowerCoordsSubmodule k U`. -/
theorem pluckerVec_mem_exteriorPowerCoordsSubmodule {R : Type*} [CommRing R] {n k : ℕ}
    {U : Submodule R (Fin n → R)} (x : Fin k → U) :
    pluckerVec (fun j ↦ (x j : Fin n → R)) ∈ exteriorPowerCoordsSubmodule k U := by
  rw [mem_exteriorPowerCoordsSubmodule]
  refine ⟨exteriorPower.ιMulti R k x, ?_⟩
  rw [exteriorPower.map_apply_ιMulti, lexPiEquiv_ιMulti]
  rfl

/-- Over a field `K`, the dimension of `exteriorPowerCoordsSubmodule k U` is
`(Module.finrank K U).choose k`. -/
theorem finrank_exteriorPowerCoordsSubmodule {K : Type*} [Field K] {n : ℕ} (k : ℕ)
    (U : Submodule K (Fin n → K)) :
    Module.finrank K (exteriorPowerCoordsSubmodule k U) = (Module.finrank K U).choose k := by
  rw [exteriorPowerCoordsSubmodule_def,
    ← LinearEquiv.finrank_eq ((lexPiEquiv K n k).submoduleMap _),
    TauCeti.exteriorPower.finrank_range_map Subtype.val_injective k]

/-- **Subspace exterior-power span of the Plücker coordinate vector (`main.tex:233, 331–333`).**
For any `k`-dimensional subspace `U ≤ Fin n → K` over a field `K` and any basis `b` of `U`,
`pluckerVec (fun j ↦ (b j : Fin n → K))` spans the coordinate image of `⋀^k U` in
`Fin (n.choose k) → K` under `lexPiEquiv K n k`. -/
theorem pluckerVec_basis_span_exteriorPower
    {K : Type*} [Field K] {n k : ℕ} {U : Submodule K (Fin n → K)}
    (b : Module.Basis (Fin k) K U) :
    Submodule.span K {pluckerVec fun j ↦ (b j : Fin n → K)} =
      (LinearMap.range (exteriorPower.map k U.subtype)).map
        (lexPiEquiv K n k).toLinearMap := by
  have hfinU : Module.finrank K U = k := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hfin_map :
      Module.finrank K (exteriorPowerCoordsSubmodule k U) = 1 := by
    rw [finrank_exteriorPowerCoordsSubmodule, hfinU, Nat.choose_self]
  have hli : LinearIndependent K (fun j ↦ (b j : Fin n → K)) :=
    b.linearIndependent.map' U.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have hne : pluckerVec (fun j ↦ (b j : Fin n → K)) ≠ 0 :=
    (pluckerVec_ne_zero_iff_linearIndependent _).mpr hli
  have hle :
      Submodule.span K {pluckerVec fun j ↦ (b j : Fin n → K)} ≤
        exteriorPowerCoordsSubmodule k U :=
    (span_singleton_le_iff_mem _ _).mpr (pluckerVec_mem_exteriorPowerCoordsSubmodule b)
  rw [← exteriorPowerCoordsSubmodule_def]
  exact Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_singleton hne, hfin_map])

end Papers.arxiv_1912_06967

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Mañas, "Revisiting Biorthogonal
   Polynomials. An $LU$ factorization discussion", arXiv:1907.04280,
   https://arxiv.org/abs/1907.04280. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1907_04280.Defs
public import Papers.arxiv_1907_04280.ChristoffelSimple
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# General Christoffel Transformations via Jets and Bordered Determinants

Formalization of the general-multiplicity and classical determinant part of Section 6.3
(Definition 9 and Propositions 38–39) of Manuel Mañas's lecture notes *"Revisiting Biorthogonal
Polynomials. An $LU$ factorization discussion"* (`arXiv:1907.04280`, `paper.tex:1614-1673`):

1. **Nodal polynomials and jet evaluation (`RootMultData`, `totalMult`, `nodalPoly`, `jetVec`)**:
   degree and monicity of `W_C(X) = ∏ (X - r_i)^{m_i}`, linearity of the Hasse-derivative jet
   map `\mathcal{J}_r`, and jet annihilation on nodal multiples `jetVec_nodalPoly_mul_eq_zero`.
2. **Bordered matrices and general Christoffel formulas (`borderedMatrix`, `quasiDetLast`,
   `christoffelJetMatrix`, `generalChristoffel_formulas`)**: Schur-complement quasi-determinant
   formulas for `\hat{P}_{1, n}(x)`, `\hat{H}_n`, and `\hat{P}_{2, n}(y)` for arbitrary root
   multiplicities, and determinant quotient `quasiDetLast_eq_det_div_det`.
3. **Simple-root specialization (`simpleRootsData`, `simpleMinorMatrix`, `simpleBorderedMatrix`,
   `christoffel_det_formula`, `classicalChristoffel_det_formula`)**: reduction of the bordered
   quasi-determinant formula to the classical Hankel determinant quotient.

## Main declarations

* `Papers.arxiv_1907_04280.RootMultData`, `Papers.arxiv_1907_04280.totalMult`,
  `Papers.arxiv_1907_04280.nodalPoly`, `Papers.arxiv_1907_04280.monic_nodalPoly`,
  `Papers.arxiv_1907_04280.natDegree_nodalPoly`, `Papers.arxiv_1907_04280.jetVec`,
  `Papers.arxiv_1907_04280.jetVec_nodalPoly_mul_eq_zero`
* `Papers.arxiv_1907_04280.borderedMatrix`, `Papers.arxiv_1907_04280.christoffelJetMatrix`,
  `Papers.arxiv_1907_04280.christoffelBorderedPoly₁`,
  `Papers.arxiv_1907_04280.christoffelBorderedNorm`,
  `Papers.arxiv_1907_04280.christoffelBorderedPoly₂`,
  `Papers.arxiv_1907_04280.generalChristoffel_formulas`,
  `Papers.arxiv_1907_04280.quasiDetLast_eq_det_div_det`
* `Papers.arxiv_1907_04280.simpleRootsData`,
  `Papers.arxiv_1907_04280.simpleMinorMatrix`,
  `Papers.arxiv_1907_04280.simpleBorderedMatrix`,
  `Papers.arxiv_1907_04280.christoffel_det_formula`,
  `Papers.arxiv_1907_04280.classicalChristoffel_det_formula`

## Source correspondence

* `paper.tex` (`arXiv:1907.04280`), Section 6.3 (Definition 9 and Propositions 38–39,
  `paper.tex:1614-1673`).

## Formalization notes

* In `paper.tex:1644` (Section 6.3, Proposition 38), the formula for $\hat{P}_{2,n}(y)$ writes
  $\boldsymbol{\mathcal{J}}_{K_{n-1}(\cdot, y)}(y)$ with kernel index $n - 1$ (undefined for
  $n = 0$ and missing the degree-$n$ summand) and an extra trailing $(y)$;
  `generalChristoffel_formulas` uses `jetVec r (cdKernelX d n y)`.
-/

public section

noncomputable section

open Finset MeasureTheory Polynomial
open scoped Matrix

namespace Papers.arxiv_1907_04280

/-! ### 1. Nodal Polynomials, Jet Evaluation, and Bordered Matrices -/

section GeneralChristoffel

variable {K : Type*}

/-- Root-multiplicity specification `[(r_1, m_1), …, (r_d, m_d)]` of a nodal polynomial
`W_C(x) = ∏_{i=1}^d (x - r_i)^{m_i}`. -/
abbrev RootMultData (K : Type*) := List (K × ℕ)

/-- Total multiplicity `N_C = ∑_{i=1}^d m_i` of `r : RootMultData K`. -/
def totalMult (r : RootMultData K) : ℕ := (r.map Prod.snd).sum

@[simp] theorem totalMult_nil : totalMult ([] : RootMultData K) = 0 := by simp [totalMult]

@[simp] theorem totalMult_cons (a : K) (m : ℕ) (rest : RootMultData K) :
    totalMult ((a, m) :: rest) = m + totalMult rest := by simp [totalMult]

/-- Monic nodal polynomial `W_C(X) = ∏_{i=1}^d (X - C r_i)^{m_i}` associated with `r`. -/
def nodalPoly [CommRing K] (r : RootMultData K) : K[X] :=
  (r.map fun p ↦ (X - C p.1) ^ p.2).prod

@[simp] theorem nodalPoly_nil [CommRing K] : nodalPoly ([] : RootMultData K) = 1 := by
  simp [nodalPoly]

@[simp] theorem nodalPoly_cons [CommRing K] (a : K) (m : ℕ) (rest : RootMultData K) :
    nodalPoly ((a, m) :: rest) = (X - C a) ^ m * nodalPoly rest := by simp [nodalPoly]

theorem monic_nodalPoly [CommRing K] (r : RootMultData K) : (nodalPoly r).Monic := by
  induction r with
  | nil => simp [monic_one]
  | cons p rest ih => rw [nodalPoly_cons]; exact ((monic_X_sub_C p.1).pow p.2).mul ih

theorem natDegree_nodalPoly [CommRing K] [Nontrivial K] (r : RootMultData K) :
    (nodalPoly r).natDegree = totalMult r := by
  induction r with
  | nil => simp
  | cons p rest ih =>
    rw [nodalPoly_cons, totalMult_cons,
      Monic.natDegree_mul ((monic_X_sub_C p.1).pow p.2) (monic_nodalPoly rest),
      Monic.natDegree_pow (monic_X_sub_C p.1) p.2, natDegree_X_sub_C, mul_one, ih]

/-- Jet evaluation map `\mathcal{J}_r[f] : Fin (totalMult r) → K` extracting
`(hasseDeriv j f).eval r_i` for `0 ≤ j < m_i`. Over a `ℚ`-algebra,
`(hasseDeriv j f).eval r_i = (derivative^[j] f).eval r_i / j!`. -/
def jetVec [CommRing K] : (r : RootMultData K) → K[X] → (Fin (totalMult r) → K)
  | [], _ => Fin.elim0 ∘ Fin.cast totalMult_nil
  | (a, m) :: rest, f =>
    Sum.elim (fun j : Fin m ↦ (Polynomial.hasseDeriv j.val f).eval a) (jetVec rest f) ∘
      finSumFinEquiv.symm ∘ Fin.cast (totalMult_cons a m rest)

@[simp] theorem jetVec_nil [CommRing K] (f : K[X]) :
    jetVec ([] : RootMultData K) f = Fin.elim0 ∘ Fin.cast totalMult_nil := by simp [jetVec]

theorem jetVec_cons [CommRing K] (a : K) (m : ℕ) (rest : RootMultData K) (f : K[X]) :
    jetVec ((a, m) :: rest) f =
      Sum.elim (fun j : Fin m ↦ (Polynomial.hasseDeriv j.val f).eval a) (jetVec rest f) ∘
        finSumFinEquiv.symm ∘ Fin.cast (totalMult_cons a m rest) := by simp [jetVec]

@[simp] theorem jetVec_zero [CommRing K] (r : RootMultData K) : jetVec r (0 : K[X]) = 0 := by
  induction r with
  | nil => ext i; exact Fin.elim0 (Fin.cast totalMult_nil i)
  | cons p rest ih =>
    ext i; rcases p with ⟨a, m⟩
    rw [jetVec_cons, Function.comp_apply, Function.comp_apply]
    cases finSumFinEquiv.symm (Fin.cast (totalMult_cons a m rest) i) with
    | inl j => simp
    | inr k => simp [ih]

theorem jetVec_add [CommRing K] (r : RootMultData K) (f g : K[X]) :
    jetVec r (f + g) = jetVec r f + jetVec r g := by
  induction r with
  | nil => ext i; exact Fin.elim0 (Fin.cast totalMult_nil i)
  | cons p rest ih =>
    ext i; rcases p with ⟨a, m⟩
    rw [jetVec_cons, Pi.add_apply, jetVec_cons, jetVec_cons, Function.comp_apply,
      Function.comp_apply, Function.comp_apply, Function.comp_apply, Function.comp_apply,
      Function.comp_apply]
    cases finSumFinEquiv.symm (Fin.cast (totalMult_cons a m rest) i) with
    | inl j => simp [map_add, eval_add]
    | inr k => simp [ih]

theorem jetVec_smul [CommRing K] (r : RootMultData K) (c : K) (f : K[X]) :
    jetVec r (c • f) = c • jetVec r f := by
  induction r with
  | nil => ext i; exact Fin.elim0 (Fin.cast totalMult_nil i)
  | cons p rest ih =>
    ext i; rcases p with ⟨a, m⟩
    rw [jetVec_cons, Pi.smul_apply, jetVec_cons, Function.comp_apply, Function.comp_apply,
      Function.comp_apply, Function.comp_apply]
    cases finSumFinEquiv.symm (Fin.cast (totalMult_cons a m rest) i) with
    | inl j =>
      simp only [Sum.elim_inl]
      rw [LinearMap.map_smul, smul_eq_C_mul, eval_mul, eval_C, smul_eq_mul]
    | inr k => simp [ih]

theorem jetVec_sum [CommRing K] {ι : Type*} (r : RootMultData K) (s : Finset ι)
    (f : ι → K[X]) : jetVec r (∑ i ∈ s, f i) = ∑ i ∈ s, jetVec r (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty, jetVec_zero]
  | insert x s hx ih => rw [sum_insert hx, sum_insert hx, jetVec_add, ih]

private lemma hasseDeriv_X_sub_C_eval [CommRing K] (a : K) (k : ℕ) :
    (Polynomial.hasseDeriv k (X - C a)).eval a = if k = 1 then 1 else 0 := by
  rcases k with _ | _ | k
  · rw [Polynomial.hasseDeriv_zero', eval_sub, eval_X, eval_C, sub_self]; simp
  · rw [Polynomial.hasseDeriv_one', derivative_sub, derivative_X, derivative_C, sub_zero, eval_one]
    simp
  · rw [map_sub, Polynomial.hasseDeriv_X (k + 1 + 1) (by omega),
      Polynomial.hasseDeriv_C (k := k + 1 + 1) a (by omega), sub_self, eval_zero]; simp

private lemma hasseDeriv_X_sub_C_pow_eval_of_lt [CommRing K] (a : K) {m j : ℕ} (hjm : j < m) :
    (Polynomial.hasseDeriv j ((X - C a) ^ m)).eval a = 0 := by
  induction m generalizing j with
  | zero => omega
  | succ m ih =>
    rw [pow_succ', Polynomial.hasseDeriv_mul, ← coe_evalRingHom, map_sum]
    refine sum_eq_zero fun ij hij ↦ ?_; rw [Finset.mem_antidiagonal] at hij
    simp only [coe_evalRingHom, eval_mul, hasseDeriv_X_sub_C_eval]
    by_cases hij1 : ij.1 = 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hij1 h), one_mul, ih (by omega)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij1), zero_mul]

private lemma hasseDeriv_X_sub_C_pow_mul_eval_of_lt [CommRing K] (a : K) {m j : ℕ}
    (hjm : j < m) (g : K[X]) : (Polynomial.hasseDeriv j ((X - C a) ^ m * g)).eval a = 0 := by
  rw [Polynomial.hasseDeriv_mul, ← coe_evalRingHom, map_sum]
  refine sum_eq_zero fun ij hij ↦ ?_; rw [Finset.mem_antidiagonal] at hij
  simp only [coe_evalRingHom, eval_mul]
  rw [hasseDeriv_X_sub_C_pow_eval_of_lt a (by omega), zero_mul]

/-- **Jet annihilation on nodal multiples**: `\mathcal{J}_r[W_C(X) g(X)] = 0` for every
`g : K[X]`. -/
theorem jetVec_nodalPoly_mul_eq_zero [CommRing K] (r : RootMultData K) (g : K[X]) :
    jetVec r (nodalPoly r * g) = 0 := by
  induction r generalizing g with
  | nil => ext i; exact Fin.elim0 (Fin.cast totalMult_nil i)
  | cons p rest ih =>
    ext i; rcases p with ⟨a, m⟩
    rw [nodalPoly_cons, mul_assoc, jetVec_cons, Function.comp_apply, Function.comp_apply,
      Pi.zero_apply]
    cases finSumFinEquiv.symm (Fin.cast (totalMult_cons a m rest) i) with
    | inl j =>
      simp only [Sum.elim_inl]
      exact hasseDeriv_X_sub_C_pow_mul_eval_of_lt a j.isLt (nodalPoly rest * g)
    | inr k =>
      simp only [Sum.elim_inr]
      have h := congrFun (ih ((X - C a) ^ m * g)) k
      rwa [← mul_assoc, mul_comm ((X - C a) ^ m) (nodalPoly rest), mul_assoc]

/-- Bordered `(N + 1) × (N + 1)` matrix built from a leading `N × N` block `A`, last column
`col`, bottom row `row`, and bottom-right entry `corner`. -/
def borderedMatrix {N : ℕ} (A : Matrix (Fin N) (Fin N) K)
    (col row : Fin N → K) (corner : K) : Matrix (Fin (N + 1)) (Fin (N + 1)) K :=
  Fin.lastCases (Fin.lastCases corner row)
    (fun i ↦ Fin.lastCases (col i) (fun j ↦ A i j))

@[simp] theorem borderedMatrix_castSucc_castSucc {N : ℕ} (A : Matrix (Fin N) (Fin N) K)
    (col row : Fin N → K) (corner : K) (i j : Fin N) :
    borderedMatrix A col row corner i.castSucc j.castSucc = A i j := by simp [borderedMatrix]

@[simp] theorem borderedMatrix_castSucc_last {N : ℕ} (A : Matrix (Fin N) (Fin N) K)
    (col row : Fin N → K) (corner : K) (i : Fin N) :
    borderedMatrix A col row corner i.castSucc (Fin.last N) = col i := by simp [borderedMatrix]

@[simp] theorem borderedMatrix_last_castSucc {N : ℕ} (A : Matrix (Fin N) (Fin N) K)
    (col row : Fin N → K) (corner : K) (j : Fin N) :
    borderedMatrix A col row corner (Fin.last N) j.castSucc = row j := by simp [borderedMatrix]

@[simp] theorem borderedMatrix_last_last {N : ℕ} (A : Matrix (Fin N) (Fin N) K)
    (col row : Fin N → K) (corner : K) :
    borderedMatrix A col row corner (Fin.last N) (Fin.last N) = corner := by simp [borderedMatrix]

@[simp] theorem borderedMatrix_submatrix_castSucc {N : ℕ} (A : Matrix (Fin N) (Fin N) K)
    (col row : Fin N → K) (corner : K) :
    (borderedMatrix A col row corner).submatrix Fin.castSucc Fin.castSucc = A := by
  ext i j; simp

/-! ### 2. General Christoffel Formulas and Determinant Quotient -/

section GeneralFormulas

variable [Field K]

private lemma quasiDetLast_bordered {N : ℕ} (A : Matrix (Fin N) (Fin N) K)
    (col row : Fin N → K) (corner : K) :
    quasiDetLast (borderedMatrix A col row corner) =
      corner - ∑ i : Fin N, ∑ j : Fin N, row i * A⁻¹ i j * col j := by
  rw [quasiDetLast_def, borderedMatrix_submatrix_castSucc]
  simp

/-- The `N_C × N_C` jet matrix `( \mathcal{J}_r[P_{1, n + i}]_j )_{i, j < N_C}`. -/
def christoffelJetMatrix (r : RootMultData K) {B : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (d : GaussBorelData B) (n : ℕ) : Matrix (Fin (totalMult r)) (Fin (totalMult r)) K :=
  fun i j ↦ jetVec r (poly₁ d (n + i.val)) j

@[simp] theorem christoffelJetMatrix_apply (r : RootMultData K) {B : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (d : GaussBorelData B) (n : ℕ) (i j : Fin (totalMult r)) :
    christoffelJetMatrix r d n i j = jetVec r (poly₁ d (n + i.val)) j := by
  rfl

/-- Bordered `(N_C + 1) × (N_C + 1)` matrix for `\hat{P}_{1, n}(x)` (`paper.tex:1633-1635`). -/
def christoffelBorderedPoly₁ (r : RootMultData K) {B : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (d : GaussBorelData B) (n : ℕ) (x : K) :
    Matrix (Fin (totalMult r + 1)) (Fin (totalMult r + 1)) K :=
  borderedMatrix (christoffelJetMatrix r d n) (fun i ↦ (poly₁ d (n + i.val)).eval x)
    (fun j ↦ jetVec r (poly₁ d (n + totalMult r)) j) ((poly₁ d (n + totalMult r)).eval x)

theorem christoffelBorderedPoly₁_def (r : RootMultData K) {B : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (d : GaussBorelData B) (n : ℕ) (x : K) :
    christoffelBorderedPoly₁ r d n x =
      borderedMatrix (christoffelJetMatrix r d n) (fun i ↦ (poly₁ d (n + i.val)).eval x)
        (fun j ↦ jetVec r (poly₁ d (n + totalMult r)) j) ((poly₁ d (n + totalMult r)).eval x) := by
  rfl

/-- Bordered `(N_C + 1) × (N_C + 1)` matrix for `\hat{H}_n` (`paper.tex:1638-1640`). -/
def christoffelBorderedNorm (r : RootMultData K) {B : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (d : GaussBorelData B) (n : ℕ) :
    Matrix (Fin (totalMult r + 1)) (Fin (totalMult r + 1)) K :=
  borderedMatrix (christoffelJetMatrix r d n) (fun i ↦ if i.val = 0 then d.H n else 0)
    (fun j ↦ jetVec r (poly₁ d (n + totalMult r)) j) 0

theorem christoffelBorderedNorm_def (r : RootMultData K) {B : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (d : GaussBorelData B) (n : ℕ) :
    christoffelBorderedNorm r d n =
      borderedMatrix (christoffelJetMatrix r d n) (fun i ↦ if i.val = 0 then d.H n else 0)
        (fun j ↦ jetVec r (poly₁ d (n + totalMult r)) j) 0 := by
  rfl

/-- Bordered `(N_C + 1) × (N_C + 1)` matrix for `\hat{P}_{2, n}(y)` (`paper.tex:1641-1645`),
using `cdKernelX d n y` in the bottom-left row. -/
def christoffelBorderedPoly₂ (r : RootMultData K) {B : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (d : GaussBorelData B) (n : ℕ) (y : K) :
    Matrix (Fin (totalMult r + 1)) (Fin (totalMult r + 1)) K :=
  borderedMatrix (christoffelJetMatrix r d n) (fun i ↦ if i.val = 0 then d.H n else 0)
    (fun j ↦ jetVec r (cdKernelX d n y) j) 0

theorem christoffelBorderedPoly₂_def (r : RootMultData K) {B : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (d : GaussBorelData B) (n : ℕ) (y : K) :
    christoffelBorderedPoly₂ r d n y =
      borderedMatrix (christoffelJetMatrix r d n) (fun i ↦ if i.val = 0 then d.H n else 0)
        (fun j ↦ jetVec r (cdKernelX d n y) j) 0 := by
  rfl

private lemma sum_range_sum_range_eq_sum_Ico {α : Type*} [AddCommMonoid α] (f : ℕ → ℕ → α) :
    ∀ n : ℕ, (∑ m ∈ range (n + 1), ∑ k ∈ range (m + 1), f k m) =
      ∑ k ∈ range (n + 1), ∑ m ∈ Ico k (n + 1), f k m
  | 0 => by simp
  | m + 1 => by
    conv_lhs => rw [sum_range_succ]
    conv_rhs => rw [sum_range_succ]
    rw [sum_range_sum_range_eq_sum_Ico f m]
    conv_lhs => arg 2; rw [sum_range_succ]
    rw [← add_assoc, Nat.Ico_succ_singleton, sum_singleton, ← sum_add_distrib]
    congr 1; refine sum_congr rfl fun k hk ↦ ?_; rw [mem_range] at hk
    rw [sum_Ico_succ_top (by omega : k ≤ m + 1)]

/-- **General Christoffel formulas (`paper.tex:1628-1647`)**: for `r : RootMultData K` with
`N_C = totalMult r > 0`, invertible jet matrix `christoffelJetMatrix r d n`, and
`(nodalPoly r).eval x ≠ 0`:
1. `\hat{P}_{1, n}(x) = W_C(x)^{-1} Θ_*(M_1(x))`,
2. `\hat{H}_n = Θ_*(M_H)`,
3. `\hat{P}_{2, n}(y) = -Θ_*(M_2(y))`. -/
theorem generalChristoffel_formulas (r : RootMultData K) {B : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (d : GaussBorelData B)
    (d_hat : GaussBorelData (christoffelBilinearForm (nodalPoly r) B))
    (n : ℕ) (x y : K) (hNC : 0 < totalMult r)
    (hA : IsUnit (christoffelJetMatrix r d n).det) (hx : (nodalPoly r).eval x ≠ 0) :
    (poly₁ d_hat n).eval x =
      ((nodalPoly r).eval x)⁻¹ * quasiDetLast (christoffelBorderedPoly₁ r d n x) ∧
    d_hat.H n = quasiDetLast (christoffelBorderedNorm r d n) ∧
    (poly₂ d_hat n).eval y =
      -quasiDetLast (christoffelBorderedPoly₂ r d n y) := by
  let N := totalMult r
  let W := nodalPoly r
  let ω := christoffelConnector W d d_hat
  let A : Matrix (Fin N) (Fin N) K := christoffelJetMatrix r d n
  let Ainv : Matrix (Fin N) (Fin N) K := A⁻¹
  let b : Fin N → K := fun j ↦ jetVec r (poly₁ d (n + N)) j
  have hW_deg : W.natDegree = N := natDegree_nodalPoly r
  have hW_monic : W.Monic := monic_nodalPoly r
  have hA_mul_inv : christoffelJetMatrix r d n * (christoffelJetMatrix r d n)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hA
  have hAA_entry : ∀ i l : Fin N,
      ∑ j : Fin N, A i j * Ainv j l = (1 : Matrix (Fin N) (Fin N) K) i l := fun i l ↦ by
    simpa [A, Ainv, Matrix.mul_apply] using congrFun (congrFun hA_mul_inv i) l
  have hconn_poly₁ : ∀ k : ℕ,
      (∑ i : Fin N, ω k (k + i.val) • poly₁ d (k + i.val)) + poly₁ d (k + N) =
        W * poly₁ d_hat k := by
    intro k
    have hc := christoffelConnector_poly₁ W d d_hat k
    have htop := christoffelConnector_superdiag_top hW_monic d d_hat k
    rw [hW_deg] at htop
    rw [hW_deg, sum_Ico_succ_top (Nat.le_add_right k N), sum_Ico_eq_sum_range,
      Nat.add_sub_cancel_left, ← Fin.sum_univ_eq_sum_range, htop, one_smul] at hc
    exact hc
  have hjet_eq : ∀ j : Fin N, (∑ i : Fin N, ω n (n + i.val) * A i j) + b j = 0 := by
    intro j
    have h0 := congrFun (jetVec_nodalPoly_mul_eq_zero r (poly₁ d_hat n)) j
    rw [← hconn_poly₁ n, jetVec_add, jetVec_sum] at h0
    simpa [A, b, christoffelJetMatrix, Pi.add_apply, Finset.sum_apply, jetVec_smul,
      Pi.smul_apply, smul_eq_mul] using h0
  have hw_eq : ∀ l : Fin N, ω n (n + l.val) = -∑ i : Fin N, b i * Ainv i l := by
    intro l
    have hsum : ∑ j : Fin N, ((∑ i : Fin N, ω n (n + i.val) * A i j) + b j) * Ainv j l = 0 := by
      simp [hjet_eq]
    simp_rw [add_mul, sum_add_distrib, sum_mul] at hsum
    have hleft :
        ∑ j : Fin N, ∑ i : Fin N, ω n (n + i.val) * A i j * Ainv j l = ω n (n + l.val) := by
      rw [sum_comm]
      simp_rw [mul_assoc, ← mul_sum, hAA_entry, Matrix.one_apply, mul_ite, mul_one, mul_zero,
        sum_ite_eq', mem_univ, ite_true]
    rw [hleft] at hsum; exact eq_neg_of_add_eq_zero_left hsum
  have hbord1 : quasiDetLast (christoffelBorderedPoly₁ r d n x) =
      (poly₁ d (n + N)).eval x -
        ∑ i : Fin N, ∑ j : Fin N, b i * Ainv i j * (poly₁ d (n + j.val)).eval x := by
    dsimp only [christoffelBorderedPoly₁, N, b, Ainv, A]; rw [quasiDetLast_bordered]
  have hbord2 : quasiDetLast (christoffelBorderedNorm r d n) =
      0 - ∑ i : Fin N, ∑ j : Fin N, b i * Ainv i j * (if j.val = 0 then d.H n else 0) := by
    dsimp only [christoffelBorderedNorm, N, b, Ainv, A]; rw [quasiDetLast_bordered]
  have hbord3 : quasiDetLast (christoffelBorderedPoly₂ r d n y) =
      0 - ∑ i : Fin N, ∑ j : Fin N,
        jetVec r (cdKernelX d n y) i * Ainv i j * (if j.val = 0 then d.H n else 0) := by
    dsimp only [christoffelBorderedPoly₂, N, Ainv, A]; rw [quasiDetLast_bordered]
  have h1 : (poly₁ d_hat n).eval x =
      (W.eval x)⁻¹ * quasiDetLast (christoffelBorderedPoly₁ r d n x) := by
    rw [hbord1]
    have hev := congrArg (Polynomial.eval x) (hconn_poly₁ n)
    rw [eval_add, eval_mul, ← coe_evalRingHom, map_sum] at hev
    simp only [coe_evalRingHom, smul_eq_C_mul, eval_mul, Polynomial.eval_C] at hev
    rw [eq_inv_mul_iff_mul_eq₀ hx, ← hev]
    simp_rw [hw_eq, neg_mul]
    rw [add_comm, sub_eq_add_neg, ← sum_neg_distrib]
    congr 1; simp only [sum_mul, ← sum_neg_distrib]; rw [sum_comm]
  let i₀ : Fin N := ⟨0, hNC⟩
  have h2 : d_hat.H n = quasiDetLast (christoffelBorderedNorm r d n) := by
    rw [hbord2]
    have hdiag : ω n (n + i₀.val) = d_hat.H n * (d.H n)⁻¹ := by
      simpa [i₀] using christoffelConnector_diag W d d_hat n
    have hsumj : ∀ i : Fin N,
        (∑ j : Fin N, b i * Ainv i j * (if j.val = 0 then d.H n else 0)) =
          b i * Ainv i i₀ * d.H n := fun i ↦ by
      rw [sum_eq_single_of_mem i₀ (mem_univ i₀), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      intro j _ hji₀; simp [show j.val ≠ 0 from fun h0 ↦ hji₀ (Fin.ext h0)]
    simp_rw [hsumj, zero_sub]
    rw [← sum_mul, ← neg_mul, ← hw_eq i₀, hdiag, mul_assoc, inv_mul_cancel₀ (d.hH n), mul_one]
  have h3 : (poly₂ d_hat n).eval y = -quasiDetLast (christoffelBorderedPoly₂ r d n y) := by
    rw [hbord3]
    have hsumj : ∀ i : Fin N,
        (∑ j : Fin N, jetVec r (cdKernelX d n y) i * Ainv i j *
          (if j.val = 0 then d.H n else 0)) =
          jetVec r (cdKernelX d n y) i * Ainv i i₀ * d.H n := fun i ↦ by
      rw [sum_eq_single_of_mem i₀ (mem_univ i₀), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      intro j _ hji₀; simp [show j.val ≠ 0 from fun h0 ↦ hji₀ (Fin.ext h0)]
    simp_rw [hsumj, zero_sub, neg_neg, ← sum_mul]
    have hcdX : cdKernelX d n y =
        ∑ k ∈ range (n + 1), C ((poly₂ d_hat k).eval y * (d_hat.H k)⁻¹) *
          (∑ m ∈ Ico k (n + 1), C (ω k m) * poly₁ d m) := by
      rw [cdKernelX_def]
      calc
        ∑ m ∈ range (n + 1), C ((poly₂ d m).eval y * (d.H m)⁻¹) * poly₁ d m
          = ∑ m ∈ range (n + 1),
              C (∑ k ∈ range (m + 1), (poly₂ d_hat k).eval y * (d_hat.H k)⁻¹ * ω k m) *
                poly₁ d m :=
              sum_congr rfl fun m _ ↦ by rw [christoffelConnector_poly₂ W d d_hat m y]
        _ = ∑ m ∈ range (n + 1), ∑ k ∈ range (m + 1),
              (C ((poly₂ d_hat k).eval y * (d_hat.H k)⁻¹) * (C (ω k m) * poly₁ d m)) := by
              refine sum_congr rfl fun m _ ↦ ?_; rw [map_sum, sum_mul]
              exact sum_congr rfl fun k _ ↦ by rw [map_mul, mul_assoc]
        _ = ∑ k ∈ range (n + 1), ∑ m ∈ Ico k (n + 1),
              C ((poly₂ d_hat k).eval y * (d_hat.H k)⁻¹) * (C (ω k m) * poly₁ d m) :=
              sum_range_sum_range_eq_sum_Ico _ n
        _ = ∑ k ∈ range (n + 1), C ((poly₂ d_hat k).eval y * (d_hat.H k)⁻¹) *
              (∑ m ∈ Ico k (n + 1), C (ω k m) * poly₁ d m) :=
              sum_congr rfl fun k _ ↦ (mul_sum ..).symm
    have hcoeff_k : ∀ k ∈ range (n + 1),
        ∑ i : Fin N, jetVec r (∑ m ∈ Ico k (n + 1), C (ω k m) * poly₁ d m) i * Ainv i i₀ =
          if k = n then d_hat.H n * (d.H n)⁻¹ else 0 := by
      intro k hk; rw [mem_range] at hk
      have htotal_k : W * poly₁ d_hat k = ∑ m ∈ Ico k (n + N + 1), C (ω k m) * poly₁ d m := by
        have hc := christoffelConnector_poly₁ W d d_hat k
        rw [hW_deg] at hc; simp_rw [smul_eq_C_mul] at hc
        rw [← hc, ← sum_subset (Ico_subset_Ico_right (by omega : k + N + 1 ≤ n + N + 1))]
        intro m hm hmn; rw [mem_Ico] at hm hmn; dsimp only [ω]
        rw [christoffelConnector_of_gt W d d_hat (by rw [hW_deg]; omega), map_zero, zero_mul]
      have hsplit_k : W * poly₁ d_hat k = (∑ m ∈ Ico k (n + 1), C (ω k m) * poly₁ d m) +
          ∑ m ∈ Ico (n + 1) (n + N + 1), C (ω k m) * poly₁ d m := by
        rw [htotal_k, ← sum_union (disjoint_left.mpr fun m hm1 hm2 ↦ by
          simp only [mem_Ico] at hm1 hm2; omega),
          Ico_union_Ico_eq_Ico (by omega : k ≤ n + 1) (by omega : n + 1 ≤ n + N + 1)]
      have hjet_k : jetVec r (∑ m ∈ Ico k (n + 1), C (ω k m) * poly₁ d m) =
          -∑ m ∈ Ico (n + 1) (n + N + 1), ω k m • jetVec r (poly₁ d m) := by
        have h0 := jetVec_nodalPoly_mul_eq_zero r (poly₁ d_hat k)
        rw [hsplit_k, jetVec_add] at h0
        exact eq_neg_of_add_eq_zero_left
          (by simpa [jetVec_sum, ← smul_eq_C_mul, jetVec_smul] using h0)
      rw [hjet_k]
      simp only [Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, neg_mul,
        Finset.sum_mul]
      rw [sum_neg_distrib, sum_comm]
      have hterm : ∀ m ∈ Ico (n + 1) (n + N + 1),
          ∑ i : Fin N, ω k m * jetVec r (poly₁ d m) i * Ainv i i₀ =
            if k = n ∧ m = n + N then -(d_hat.H n * (d.H n)⁻¹) else 0 := by
        intro m hm; rw [mem_Ico] at hm
        by_cases hmn : m = n + N
        · subst hmn; by_cases hkn : k = n
          · subst k
            have htop : ω n (n + N) = 1 := by
              have := christoffelConnector_superdiag_top hW_monic d d_hat n; rwa [hW_deg] at this
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, rfl⟩ h), htop]
            simp_rw [one_mul]
            have hdiag : ω n (n + i₀.val) = d_hat.H n * (d.H n)⁻¹ := by
              simpa [i₀] using christoffelConnector_diag W d d_hat n
            change ∑ i : Fin N, b i * Ainv i i₀ = -(d_hat.H n * (d.H n)⁻¹)
            rw [← hdiag, hw_eq i₀, neg_neg]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hkn)]
            dsimp only [ω]
            rw [christoffelConnector_of_gt W d d_hat (by rw [hW_deg]; omega)]; simp
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hmn)]
          let l : Fin N := ⟨m - n, by omega⟩
          have hml : n + l.val = m := by dsimp [l]; omega
          have hli₀ : l ≠ i₀ := fun h ↦ by
            have : l.val = 0 := congrArg Fin.val h; dsimp [l] at this; omega
          have hrow_l : ∀ i : Fin N, jetVec r (poly₁ d m) i = A l i :=
            fun i ↦ by rw [← hml]; rfl
          simp_rw [hrow_l, mul_assoc]
          rw [← mul_sum, hAA_entry, Matrix.one_apply_ne hli₀, mul_zero]
      rw [sum_congr rfl hterm]
      by_cases hkn : k = n
      · subst k
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), sum_eq_single (n + N)]
        · simp
        · intro m _ hmne; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hmne)]
        · intro hmem; exact absurd (mem_Ico.mpr ⟨by omega, by omega⟩) hmem
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkn),
          sum_eq_zero fun m _ ↦ ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hkn), neg_zero]
    have hinner : ∀ k ∈ range (n + 1),
        (∑ i : Fin N, (poly₂ d_hat k).eval y * (d_hat.H k)⁻¹ *
          jetVec r (∑ m ∈ Ico k (n + 1), C (ω k m) * poly₁ d m) i * Ainv i i₀) =
          if k = n then (poly₂ d_hat n).eval y * (d.H n)⁻¹ else 0 := by
      intro k hk; simp_rw [mul_assoc, ← mul_sum, hcoeff_k k hk]
      by_cases hkn : k = n
      · subst k
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
        congr 1; rw [← mul_assoc, inv_mul_cancel₀ (d_hat.hH n), one_mul]
      · simp [hkn]
    have hjet_cd : (∑ i : Fin N, jetVec r (cdKernelX d n y) i * Ainv i i₀) =
        (poly₂ d_hat n).eval y * (d.H n)⁻¹ := by
      rw [hcdX, jetVec_sum]; simp only [Finset.sum_apply, Finset.sum_mul]; rw [sum_comm]
      have hrew : ∀ k ∈ range (n + 1),
          (∑ i : Fin N, jetVec r (C ((poly₂ d_hat k).eval y * (d_hat.H k)⁻¹) *
            ∑ m ∈ Ico k (n + 1), C (ω k m) * poly₁ d m) i * Ainv i i₀) =
          ∑ i : Fin N, (poly₂ d_hat k).eval y * (d_hat.H k)⁻¹ *
            jetVec r (∑ m ∈ Ico k (n + 1), C (ω k m) * poly₁ d m) i * Ainv i i₀ :=
        fun k _ ↦ sum_congr rfl fun i _ ↦ by
          rw [← smul_eq_C_mul, jetVec_smul, Pi.smul_apply, smul_eq_mul]
      rw [sum_congr rfl hrew, sum_congr rfl hinner, sum_ite_eq',
        ite_eq_left_iff.mpr (fun h ↦ absurd (mem_range.mpr (Nat.lt_succ_self n)) h)]
    rw [hjet_cd, mul_assoc, inv_mul_cancel₀ (d.hH n), mul_one]
  exact ⟨h1, h2, h3⟩

/-- Determinant quotient representation of `quasiDetLast`: when the leading `N × N`
block `M.submatrix Fin.castSucc Fin.castSucc` is nonsingular,
`quasiDetLast M = M.det / (M.submatrix Fin.castSucc Fin.castSucc).det`. -/
theorem quasiDetLast_eq_det_div_det {N : ℕ} (M : Matrix (Fin (N + 1)) (Fin (N + 1)) K)
    (hA : (M.submatrix Fin.castSucc Fin.castSucc).det ≠ 0) :
    quasiDetLast M = M.det / (M.submatrix Fin.castSucc Fin.castSucc).det := by
  let A : Matrix (Fin N) (Fin N) K := M.submatrix Fin.castSucc Fin.castSucc
  let col : Matrix (Fin N) (Fin 1) K := fun a _ ↦ M a.castSucc (Fin.last N)
  let row : Matrix (Fin 1) (Fin N) K := fun _ b ↦ M (Fin.last N) b.castSucc
  let corner : Matrix (Fin 1) (Fin 1) K := fun _ _ ↦ M (Fin.last N) (Fin.last N)
  have hsub : M.submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks A col row corner := by
    ext i j; cases i with
    | inl a => cases j with | inl b => rfl | inr b => fin_cases b; rfl
    | inr a => fin_cases a; cases j with | inl b => rfl | inr b => fin_cases b; rfl
  have hdet_blocks := Matrix.det_fromBlocks_of_mul_eq_left col corner
    (Matrix.nonsing_inv_mul_cancel_right A row (isUnit_iff_ne_zero.mpr hA))
  rw [← hsub, Matrix.det_submatrix_equiv_self finSumFinEquiv M, Matrix.det_fin_one] at hdet_blocks
  have hschur : (corner - row * A⁻¹ * col) 0 0 = quasiDetLast M := by
    rw [quasiDetLast_def, Matrix.sub_apply, Matrix.mul_apply]
    simp_rw [Matrix.mul_apply]; dsimp only [corner, row, col, A]
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  rw [hschur] at hdet_blocks; rw [eq_div_iff hA, mul_comm]; exact hdet_blocks.symm

end GeneralFormulas

/-! ### 3. Simple-Root Specialization and Classical Christoffel Determinant Formula -/

/-- Root-multiplicity data `[(r_0, 1), …, (r_{N-1}, 1)]` for `N` simple roots
`roots : Fin N → K`. -/
def simpleRootsData {N : ℕ} (roots : Fin N → K) : RootMultData K :=
  (List.ofFn roots).map (fun r ↦ (r, 1))

theorem simpleRootsData_def {N : ℕ} (roots : Fin N → K) :
    simpleRootsData roots = (List.ofFn roots).map (fun r ↦ (r, 1)) := by
  rfl

theorem totalMult_simpleRootsData {N : ℕ} (roots : Fin N → K) :
    totalMult (simpleRootsData roots) = N := by
  simp [totalMult, simpleRootsData, Function.comp_def]

theorem nodalPoly_simpleRootsData [CommRing K] {N : ℕ} (roots : Fin N → K) :
    nodalPoly (simpleRootsData roots) = ∏ i : Fin N, (X - C (roots i)) := by
  simp [nodalPoly, simpleRootsData, Function.comp_def, List.prod_ofFn]

/-- Leading `N × N` evaluation matrix `( P_{n + i}(r_j) )_{i, j < N}` in the classical
Christoffel formula. -/
def simpleMinorMatrix [CommRing K] {N : ℕ} (P : ℕ → K[X]) (roots : Fin N → K) (n : ℕ) :
    Matrix (Fin N) (Fin N) K := fun i j ↦ (P (n + i.val)).eval (roots j)

@[simp] theorem simpleMinorMatrix_apply [CommRing K] {N : ℕ} (P : ℕ → K[X])
    (roots : Fin N → K) (n : ℕ) (i j : Fin N) :
    simpleMinorMatrix P roots n i j = (P (n + i.val)).eval (roots j) := by
  rfl

private lemma jetVec_congr [CommRing K] {r₁ r₂ : RootMultData K} (hr : r₁ = r₂) (f : K[X])
    (i : Fin (totalMult r₁)) :
    jetVec r₁ f i = jetVec r₂ f (Fin.cast (congrArg totalMult hr) i) := by subst hr; rfl

private lemma jetVec_simpleRootsData [CommRing K] {N : ℕ} (roots : Fin N → K) (f : K[X])
    (j : Fin N) :
    jetVec (simpleRootsData roots) f (Fin.cast (totalMult_simpleRootsData roots).symm j) =
      f.eval (roots j) := by
  induction N with
  | zero => exact Fin.elim0 j
  | succ N ih =>
    have hlist : simpleRootsData roots = (roots 0, 1) :: simpleRootsData (Fin.tail roots) := by
      simp [simpleRootsData, List.ofFn_succ]; rfl
    rw [jetVec_congr hlist]
    refine Fin.cases ?_ ?_ j
    · have hidx : Fin.cast (congrArg totalMult hlist)
          (Fin.cast (totalMult_simpleRootsData roots).symm 0) =
          Fin.cast (totalMult_cons (roots 0) 1 (simpleRootsData (Fin.tail roots))).symm
            (finSumFinEquiv (Sum.inl 0)) := by ext; simp
      rw [hidx, jetVec_cons]; simp
    · intro j'
      have hidx : Fin.cast (congrArg totalMult hlist)
          (Fin.cast (totalMult_simpleRootsData roots).symm j'.succ) =
          Fin.cast (totalMult_cons (roots 0) 1 (simpleRootsData (Fin.tail roots))).symm
            (finSumFinEquiv (Sum.inr
              (Fin.cast (totalMult_simpleRootsData (Fin.tail roots)).symm j'))) := by
        ext; simp [Nat.add_comm]
      rw [hidx, jetVec_cons]; simp [ih (Fin.tail roots) j', Fin.tail]

section ClassicalDet
variable [Field K]

/-- Bordered `(N + 1) × (N + 1)` evaluation matrix in the classical Christoffel formula
(`paper.tex:1663-1667`). -/
def simpleBorderedMatrix {N : ℕ} (P : ℕ → K[X]) (roots : Fin N → K) (n : ℕ) (x : K) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) K :=
  borderedMatrix (simpleMinorMatrix P roots n) (fun i ↦ (P (n + i.val)).eval x)
    (fun j ↦ (P (n + N)).eval (roots j)) ((P (n + N)).eval x)

theorem simpleBorderedMatrix_def {N : ℕ} (P : ℕ → K[X]) (roots : Fin N → K) (n : ℕ) (x : K) :
    simpleBorderedMatrix P roots n x =
      borderedMatrix (simpleMinorMatrix P roots n) (fun i ↦ (P (n + i.val)).eval x)
        (fun j ↦ (P (n + N)).eval (roots j)) ((P (n + N)).eval x) := by
  rfl

private lemma poly₁_congr {B : K[X] →ₗ[K] K[X] →ₗ[K] K} {W₁ W₂ : K[X]} (hW : W₁ = W₂)
    (d : GaussBorelData (christoffelBilinearForm W₁ B)) (n : ℕ) :
    poly₁ (hW ▸ d : GaussBorelData (christoffelBilinearForm W₂ B)) n = poly₁ d n := by subst hW; rfl

/-- **Determinant quotient formula for simple Christoffel roots**: for `N > 0` simple roots
`r_0, …, r_{N-1}` with nonsingular minor matrix `( P_{1, n + i}(r_j) )_{i, j < N}` and
`∏_i (x - r_i) ≠ 0`, `\hat{P}_{1, n}(x)` is `(∏_i (x - r_i))^{-1}` times the ratio of the
bordered and minor determinants. -/
theorem christoffel_det_formula {N : ℕ} (roots : Fin N → K) {B : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (d : GaussBorelData B)
    (d_hat : GaussBorelData (christoffelBilinearForm (∏ i : Fin N, (X - C (roots i))) B))
    (n : ℕ) (x : K) (hN : 0 < N)
    (hMinor : (simpleMinorMatrix (poly₁ d) roots n).det ≠ 0)
    (hx : (∏ i : Fin N, (x - roots i)) ≠ 0) :
    (poly₁ d_hat n).eval x = (∏ i : Fin N, (x - roots i))⁻¹ *
      ((simpleBorderedMatrix (poly₁ d) roots n x).det /
        (simpleMinorMatrix (poly₁ d) roots n).det) := by
  let r := simpleRootsData roots
  have htot : totalMult r = N := totalMult_simpleRootsData roots
  have hnodal : nodalPoly r = ∏ i : Fin N, (X - C (roots i)) := nodalPoly_simpleRootsData roots
  let d_hat' : GaussBorelData (christoffelBilinearForm (nodalPoly r) B) := hnodal.symm ▸ d_hat
  let e : Fin N ≃ Fin (totalMult r) := finCongr htot.symm
  have hjet_reidx : (christoffelJetMatrix r d n).submatrix e e =
      simpleMinorMatrix (poly₁ d) roots n := by
    ext i j; simp only [Matrix.submatrix_apply, christoffelJetMatrix, e, finCongr_apply]
    exact jetVec_simpleRootsData roots (poly₁ d (n + i.val)) j
  have hA_det : (christoffelJetMatrix r d n).det = (simpleMinorMatrix (poly₁ d) roots n).det := by
    rw [← hjet_reidx, Matrix.det_submatrix_equiv_self]
  have hA_unit : IsUnit (christoffelJetMatrix r d n).det :=
    isUnit_iff_ne_zero.mpr (hA_det ▸ hMinor)
  have hx_nodal : (nodalPoly r).eval x ≠ 0 := by
    rw [hnodal, ← coe_evalRingHom, map_prod]; simpa using hx
  obtain ⟨hgen, _, _⟩ :=
    generalChristoffel_formulas r d d_hat' n x x (htot.symm ▸ hN) hA_unit hx_nodal
  let e1 : Fin (N + 1) ≃ Fin (totalMult r + 1) := finCongr (by omega)
  have he1_last : e1 (Fin.last N) = Fin.last (totalMult r) := by ext; simp [e1, htot]
  have he1_cast : ∀ k : Fin N, e1 k.castSucc = (e k).castSucc := fun k ↦ by ext; simp [e1, e]
  have hbord_reidx : (christoffelBorderedPoly₁ r d n x).submatrix e1 e1 =
      simpleBorderedMatrix (poly₁ d) roots n x := by
    ext i j
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simp only [Matrix.submatrix_apply, he1_last, christoffelBorderedPoly₁,
        borderedMatrix_last_last, simpleBorderedMatrix, htot]
    · simp only [Matrix.submatrix_apply, he1_last, he1_cast, christoffelBorderedPoly₁,
        borderedMatrix_last_castSucc, simpleBorderedMatrix, htot]
      exact jetVec_simpleRootsData roots (poly₁ d (n + N)) j'
    · simp only [Matrix.submatrix_apply, he1_cast, he1_last, christoffelBorderedPoly₁,
        borderedMatrix_castSucc_last, simpleBorderedMatrix]; rfl
    · simp only [Matrix.submatrix_apply, he1_cast, christoffelBorderedPoly₁,
        borderedMatrix_castSucc_castSucc, christoffelJetMatrix, simpleBorderedMatrix]
      exact jetVec_simpleRootsData roots (poly₁ d (n + i'.val)) j'
  have hbord_det : (christoffelBorderedPoly₁ r d n x).det =
      (simpleBorderedMatrix (poly₁ d) roots n x).det := by
    rw [← hbord_reidx, Matrix.det_submatrix_equiv_self]
  have hlead_eq : (christoffelBorderedPoly₁ r d n x).submatrix Fin.castSucc Fin.castSucc =
      christoffelJetMatrix r d n := by ext a b; simp [christoffelBorderedPoly₁]
  rw [← poly₁_congr hnodal.symm d_hat n, hgen, hnodal, ← coe_evalRingHom, map_prod,
    quasiDetLast_eq_det_div_det _ (by rw [hlead_eq, hA_det]; exact hMinor),
    hbord_det, hlead_eq, hA_det]; simp

/-- **Classical Christoffel determinant formula (`paper.tex:1661-1673`)**: in the Hankel case
(`S₁ = S₂` and `\hat{S}_1 = \hat{S}_2`) for `N > 0` simple roots `r_0, …, r_{N-1}`,
`\hat{P}_n(x)` is `(∏_{i=0}^{N-1} (x - r_i))^{-1}` times the quotient of the `(N + 1) × (N + 1)`
bordered determinant by the `N × N` minor determinant. -/
theorem classicalChristoffel_det_formula {N : ℕ} (roots : Fin N → K)
    {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (d : GaussBorelData B)
    (d_hat : GaussBorelData (christoffelBilinearForm (∏ i : Fin N, (X - C (roots i))) B))
    (hS : d.S₁ = d.S₂) (hS_hat : d_hat.S₁ = d_hat.S₂)
    (n : ℕ) (x : K) (hN : 0 < N)
    (hMinor : (simpleMinorMatrix (poly₂ d) roots n).det ≠ 0)
    (hx : (∏ i : Fin N, (x - roots i)) ≠ 0) :
    (poly₂ d_hat n).eval x = (∏ i : Fin N, (x - roots i))⁻¹ *
      ((simpleBorderedMatrix (poly₂ d) roots n x).det /
        (simpleMinorMatrix (poly₂ d) roots n).det) := by
  have hpoly : poly₁ d = poly₂ d := by ext k; rw [poly₁_def, poly₂_def, hS]
  have hpoly_hat : poly₁ d_hat = poly₂ d_hat := by ext k; rw [poly₁_def, poly₂_def, hS_hat]
  rw [← hpoly_hat, ← hpoly]
  exact christoffel_det_formula roots d d_hat n x hN (hpoly ▸ hMinor) hx

end ClassicalDet
end GeneralChristoffel
end Papers.arxiv_1907_04280

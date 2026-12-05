module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_1901_11109.Defs

import Mathlib.Tactic.FinCases
import PaperLib.LinearAlgebra.Determinant.Condensation
import Papers.arxiv_1901_11109.MainTheorems

/-!
# Examples and Concrete Witnesses for the Double Sylvester Determinant

This module formalizes Examples 2.3 and 2.4 from Section 2 of Darij Grinberg,
*A double Sylvester determinant*, `arXiv:1901.11109v3`
(DOI `10.26493/1855-3974.2248.d3f`, `CC0 1.0`: `https://creativecommons.org/publicdomain/zero/1.0/`,
`bisyl.tex`, lines 295–407), together with concrete integer non-vacuity and hypothesis-sharpness
witnesses:

1. **Case $k = 1$ and Chiò pivotal condensation (`finEquivPowersetCardOne`,
   `det_chioCondensation_last`, `det_dvd_det_doubleSylvester_one_of_chio`)**:
   Reindexing `doubleSylvester 1 A B` along the singleton bijection
   `Fin n ≃ Set.powersetCard (Fin n) 1` when `B (Fin.last n) (Fin.last n) = 0` factors the matrix
   as a diagonal scaling of the lower-right Chiò condensation matrix, whose determinant equals
   `A (Fin.last n) (Fin.last n) ^ (n - 1) * A.det` for `1 ≤ n`.
2. **Case $k = 2$ and border-ones matrices (`ltPairEquivPowersetCardTwo`,
   `det_submatrixCard_appendLast_pair`, `doubleSylvester_two_border_ones_apply`,
   `det_mul_det_dvd_det_doubleSylvester_two_border_ones`)**:
   Reindexing along `{p : Fin n × Fin n // p.1 < p.2} ≃ Set.powersetCard (Fin n) 2` expresses each
   entry of `doubleSylvester 2 A B` as a product of `3 × 3` determinants, recovering the
   Grinberg–Olver determinant divisibility when the last row and column of `A` and `B` have `0` at
   `(Fin.last n, Fin.last n)` and `1` elsewhere.
3. **Concrete integer witnesses (`doubleSylvester_fin_four_border_ones_witness`,
   `exists_not_det_dvd_doubleSylvester_of_right_last_ne_zero`,
   `exists_not_det_mul_dvd_doubleSylvester_of_left_last_ne_zero`)**:
   An explicit `4 × 4` non-vacuity witness with `A.det = -11`, `B.det = -5`, and
   `(doubleSylvester 2 A B).det = 825`, together with `3 × 3` sharpness counterexamples showing
   that neither `B (Fin.last n) (Fin.last n) = 0` nor `A (Fin.last n) (Fin.last n) = 0` can be
   omitted.

## Main declarations

* `Papers.arxiv_1901_11109.finEquivPowersetCardOne`,
  `Papers.arxiv_1901_11109.finEquivPowersetCardOne_apply`,
  `Papers.arxiv_1901_11109.finEquivPowersetCardOne_symm_apply`
* `Papers.arxiv_1901_11109.det_submatrixCard_appendLast_singleton`,
  `Papers.arxiv_1901_11109.doubleSylvester_one_submatrix_eq`,
  `Papers.arxiv_1901_11109.det_chioCondensation_last`,
  `Papers.arxiv_1901_11109.det_dvd_det_doubleSylvester_one_of_chio`
* `Papers.arxiv_1901_11109.ltPairEquivPowersetCardTwo`,
  `Papers.arxiv_1901_11109.ltPairEquivPowersetCardTwo_apply`,
  `Papers.arxiv_1901_11109.ltPairEquivPowersetCardTwo_symm_apply`
* `Papers.arxiv_1901_11109.det_submatrixCard_appendLast_pair`,
  `Papers.arxiv_1901_11109.doubleSylvester_two_border_ones_apply`,
  `Papers.arxiv_1901_11109.det_mul_det_dvd_det_doubleSylvester_two_border_ones`
* `Papers.arxiv_1901_11109.doubleSylvester_fin_four_border_ones_witness`,
  `Papers.arxiv_1901_11109.exists_not_det_dvd_doubleSylvester_of_right_last_ne_zero`,
  `Papers.arxiv_1901_11109.exists_not_det_mul_dvd_doubleSylvester_of_left_last_ne_zero`

## Source correspondence

All references are to `bisyl.tex` (`arXiv:1901.11109v3`), Section 2 (lines 295–407):

* Example 2.3 (lines 295–333): `finEquivPowersetCardOne`,
  `det_submatrixCard_appendLast_singleton`, `doubleSylvester_one_submatrix_eq`,
  `det_chioCondensation_last`, `det_dvd_det_doubleSylvester_one_of_chio`.
* Example 2.4 (lines 335–407): `ltPairEquivPowersetCardTwo`,
  `det_submatrixCard_appendLast_pair`, `doubleSylvester_two_border_ones_apply`,
  `det_mul_det_dvd_det_doubleSylvester_two_border_ones`.
-/

@[expose] public section

namespace Papers.arxiv_1901_11109

section IndexEquivs

private theorem orderEmbOfFin_pair_apply {α : Type*} [LinearOrder α] {a b : α} (hab : a < b)
    (x : Fin 2) :
    ({a, b} : Finset α).orderEmbOfFin (Finset.card_pair hab.ne) x = ![a, b] x := by
  have h := Finset.orderEmbOfFin_unique (Finset.card_pair hab.ne)
    (f := ![a, b]) (fun k ↦ by fin_cases k <;> simp)
    (Fin.strictMono_iff_lt_succ.2 fun k ↦ by fin_cases k; exact hab)
  exact congrFun h.symm x

/-- **Example 2.3**: Bijection between `Fin n` and `1`-element subsets of `Fin n`, sending `i` to
`{i}`. -/
def finEquivPowersetCardOne {n : ℕ} : Fin n ≃ Set.powersetCard (Fin n) 1 where
  toFun i := ⟨{i}, Finset.card_singleton i⟩
  invFun s := s.1.orderEmbOfFin s.2 0
  left_inv i := Finset.orderEmbOfFin_singleton i 0
  right_inv s := by
    apply Subtype.ext
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · exact Finset.singleton_subset_iff.mpr (Finset.orderEmbOfFin_mem s.1 s.2 0)
    · rw [Finset.card_singleton, s.2]

/-- Evaluating `finEquivPowersetCardOne` yields the singleton `{i}`. -/
@[simp]
theorem finEquivPowersetCardOne_apply {n : ℕ} (i : Fin n) :
    finEquivPowersetCardOne i = ⟨{i}, Finset.card_singleton i⟩ :=
  rfl

/-- Evaluating `finEquivPowersetCardOne.symm` extracts the unique element via `orderEmbOfFin`. -/
@[simp]
theorem finEquivPowersetCardOne_symm_apply {n : ℕ} (s : Set.powersetCard (Fin n) 1) :
    finEquivPowersetCardOne.symm s = s.1.orderEmbOfFin s.2 0 :=
  rfl

/-- **Example 2.4**: Bijection between strictly increasing pairs
`{p : Fin n × Fin n // p.1 < p.2}` and `2`-element subsets of `Fin n`, sending `(i, j)` to
`{i, j}`. -/
def ltPairEquivPowersetCardTwo {n : ℕ} :
    {p : Fin n × Fin n // p.1 < p.2} ≃ Set.powersetCard (Fin n) 2 where
  toFun p := ⟨{p.1.1, p.1.2}, Finset.card_pair p.2.ne⟩
  invFun s :=
    ⟨(s.1.orderEmbOfFin s.2 0, s.1.orderEmbOfFin s.2 1),
      (s.1.orderEmbOfFin s.2).strictMono (by decide)⟩
  left_inv p := by
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · exact orderEmbOfFin_pair_apply p.2 0
    · exact orderEmbOfFin_pair_apply p.2 1
  right_inv s := by
    apply Subtype.ext
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · exact Finset.insert_subset_iff.mpr
        ⟨Finset.orderEmbOfFin_mem s.1 s.2 0,
          Finset.singleton_subset_iff.mpr (Finset.orderEmbOfFin_mem s.1 s.2 1)⟩
    · rw [s.2, Finset.card_pair ((s.1.orderEmbOfFin s.2).strictMono (by decide)).ne]

/-- Evaluating `ltPairEquivPowersetCardTwo` yields the pair `{p.1.1, p.1.2}`. -/
@[simp]
theorem ltPairEquivPowersetCardTwo_apply {n : ℕ} (p : {p : Fin n × Fin n // p.1 < p.2}) :
    ltPairEquivPowersetCardTwo p = ⟨{p.1.1, p.1.2}, Finset.card_pair p.2.ne⟩ :=
  rfl

/-- Evaluating `ltPairEquivPowersetCardTwo.symm` returns the increasing pair of elements of `s`. -/
@[simp]
theorem ltPairEquivPowersetCardTwo_symm_apply {n : ℕ} (s : Set.powersetCard (Fin n) 2) :
    ltPairEquivPowersetCardTwo.symm s =
      ⟨(s.1.orderEmbOfFin s.2 0, s.1.orderEmbOfFin s.2 1),
        (s.1.orderEmbOfFin s.2).strictMono (by decide)⟩ :=
  rfl

end IndexEquivs

section MatrixExamples

open Matrix

private theorem orderEmbOfFin_finEquivPowersetCardOne {n : ℕ} (i : Fin n) (x : Fin 1) :
    (finEquivPowersetCardOne i).1.orderEmbOfFin (finEquivPowersetCardOne i).2 x = i := by
  simp

private theorem orderEmbOfFin_appendLast_ltPair {n : ℕ} {i j : Fin n} (hij : i < j) (r : Fin 3) :
    (appendLast (ltPairEquivPowersetCardTwo ⟨(i, j), hij⟩)).1.orderEmbOfFin
      (appendLast (ltPairEquivPowersetCardTwo ⟨(i, j), hij⟩)).2 r =
      ![i.castSucc, j.castSucc, Fin.last n] r := by
  fin_cases r
  · change (appendLast _).1.orderEmbOfFin _ (0 : Fin 2).castSucc = i.castSucc
    rw [orderEmbOfFin_appendLast_castSucc]
    simp [orderEmbOfFin_pair_apply hij 0]
  · change (appendLast _).1.orderEmbOfFin _ (1 : Fin 2).castSucc = j.castSucc
    rw [orderEmbOfFin_appendLast_castSucc]
    simp [orderEmbOfFin_pair_apply hij 1]
  · change (appendLast _).1.orderEmbOfFin _ (Fin.last 2) = Fin.last n
    rw [orderEmbOfFin_appendLast_last]

private def finOneSumEquivFinSucc (n : ℕ) : Fin 1 ⊕ Fin n ≃ Fin (n + 1) where
  toFun := Sum.elim (fun _ ↦ Fin.last n) Fin.castSucc
  invFun := Fin.lastCases (Sum.inl 0) Sum.inr
  left_inv x := by
    rcases x with a | i
    · rw [Subsingleton.elim a 0]
      simp
    · simp
  right_inv x := by
    induction x using Fin.lastCases with
    | last => simp
    | cast i => simp

/-- **Example 2.3**: Explicit `2 × 2` determinant formula for the `(appendLast {i}, appendLast {j})`
minor of an `(n + 1) × (n + 1)` matrix `A`. -/
theorem det_submatrixCard_appendLast_singleton {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (i j : Fin n) :
    (submatrixCard A
        (appendLast (finEquivPowersetCardOne i))
        (appendLast (finEquivPowersetCardOne j))).det =
      A i.castSucc j.castSucc * A (Fin.last n) (Fin.last n) -
        A i.castSucc (Fin.last n) * A (Fin.last n) j.castSucc := by
  rw [det_fin_two]
  have h00 := submatrixCard_appendLast_castSucc_castSucc A
    (finEquivPowersetCardOne i) (finEquivPowersetCardOne j) 0 0
  have h01 := submatrixCard_appendLast_castSucc_last A
    (finEquivPowersetCardOne i) (finEquivPowersetCardOne j) 0
  have h10 := submatrixCard_appendLast_last_castSucc A
    (finEquivPowersetCardOne i) (finEquivPowersetCardOne j) 0
  have h11 := submatrixCard_appendLast_last_last A
    (finEquivPowersetCardOne i) (finEquivPowersetCardOne j)
  rw [orderEmbOfFin_finEquivPowersetCardOne] at h00 h01
  rw [orderEmbOfFin_finEquivPowersetCardOne] at h00 h10
  rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl,
    show (1 : Fin 2) = Fin.last 1 from rfl, h00, h01, h10, h11]

/-- **Example 2.3**: When `B (Fin.last n) (Fin.last n) = 0`, reindexing `doubleSylvester 1 A B`
along `finEquivPowersetCardOne` factors the matrix as a two-sided diagonal scaling of the
lower-right `2 × 2` Chiò minor matrix of `A`. -/
theorem doubleSylvester_one_submatrix_eq {n : ℕ} {R : Type*} [CommRing R]
    (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (hB : B (Fin.last n) (Fin.last n) = 0) :
    (doubleSylvester 1 A B).submatrix finEquivPowersetCardOne finEquivPowersetCardOne =
      diagonal (fun i ↦ -B i.castSucc (Fin.last n)) *
        (Matrix.of fun i j : Fin n ↦
          A i.castSucc j.castSucc * A (Fin.last n) (Fin.last n) -
            A i.castSucc (Fin.last n) * A (Fin.last n) j.castSucc) *
        diagonal (fun j ↦ B (Fin.last n) j.castSucc) := by
  ext i j
  rw [submatrix_apply, doubleSylvester_apply, det_submatrixCard_appendLast_singleton,
    det_submatrixCard_appendLast_singleton, hB, mul_zero, zero_sub]
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply]
  ring

/-- **Example 2.3**: Chiò's pivotal condensation identity at the lower-right corner
`(Fin.last n, Fin.last n)`: for `1 ≤ n` and any `(n + 1) × (n + 1)` matrix `A` over a commutative
ring `R`, the determinant of the `n × n` matrix of `2 × 2` corner minors equals
`A (Fin.last n) (Fin.last n) ^ (n - 1) * A.det`. -/
theorem det_chioCondensation_last {n : ℕ} {R : Type*} [CommRing R] (hn : 1 ≤ n)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    (Matrix.of fun i j : Fin n ↦
      A i.castSucc j.castSucc * A (Fin.last n) (Fin.last n) -
        A i.castSucc (Fin.last n) * A (Fin.last n) j.castSucc).det =
      A (Fin.last n) (Fin.last n) ^ (n - 1) * A.det := by
  let e := finOneSumEquivFinSucc n
  let M : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) R := A.submatrix e e
  have hM : M = fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ :=
    (fromBlocks_toBlocks M).symm
  have hBM :
      borderedMinor M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ =
        Matrix.of fun i j : Fin n ↦
          A i.castSucc j.castSucc * A (Fin.last n) (Fin.last n) -
            A i.castSucc (Fin.last n) * A (Fin.last n) j.castSucc := by
    ext i j
    rw [borderedMinor_one_apply, of_apply]
    simp only [toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂, of_apply, M, submatrix_apply, e,
      finOneSumEquivFinSucc, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr]
    ring
  have hdet := det_borderedMinor M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ hn
  rw [hBM, ← hM, det_fin_one] at hdet
  have hM11 : M.toBlocks₁₁ 0 0 = A (Fin.last n) (Fin.last n) := by
    simp [toBlocks₁₁, M, e, finOneSumEquivFinSucc]
  have hMdet : M.det = A.det := det_submatrix_equiv_self e A
  rw [hM11, hMdet] at hdet
  exact hdet

/-- **Example 2.3**: For `k = 1`, `1 ≤ n`, and `B (Fin.last n) (Fin.last n) = 0`, `A.det` divides
`(doubleSylvester 1 A B).det` directly by diagonal factoring and lower-right Chiò condensation. -/
theorem det_dvd_det_doubleSylvester_one_of_chio {n : ℕ} {R : Type*} [CommRing R] (hn : 1 ≤ n)
    (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (hB : B (Fin.last n) (Fin.last n) = 0) :
    A.det ∣ (doubleSylvester 1 A B).det := by
  rw [← det_submatrix_equiv_self finEquivPowersetCardOne (doubleSylvester 1 A B),
    doubleSylvester_one_submatrix_eq A B hB, det_mul, det_mul, det_chioCondensation_last hn A]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) _

/-- **Example 2.4**: Explicit `3 × 3` determinant formula for the
`(appendLast {i, j}, appendLast {k', l'})` minor of an `(n + 1) × (n + 1)` matrix `A`, where
`i < j` and `k' < l'`. -/
theorem det_submatrixCard_appendLast_pair {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) {i j k' l' : Fin n} (hij : i < j)
    (hkl : k' < l') :
    (submatrixCard A
        (appendLast (ltPairEquivPowersetCardTwo ⟨(i, j), hij⟩))
        (appendLast (ltPairEquivPowersetCardTwo ⟨(k', l'), hkl⟩))).det =
      (Matrix.of fun r c : Fin 3 ↦
        A (![i.castSucc, j.castSucc, Fin.last n] r)
          (![k'.castSucc, l'.castSucc, Fin.last n] c)).det := by
  congr 1
  ext r c
  rw [submatrixCard_apply, of_apply, orderEmbOfFin_appendLast_ltPair hij r,
    orderEmbOfFin_appendLast_ltPair hkl c]

private theorem det_submatrixCard_appendLast_pair_border_ones {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (hM0 : M (Fin.last n) (Fin.last n) = 0)
    (hMrow : ∀ r : Fin n, M (Fin.last n) r.castSucc = 1)
    (hMcol : ∀ r : Fin n, M r.castSucc (Fin.last n) = 1)
    (p q : {p : Fin n × Fin n // p.1 < p.2}) :
    (submatrixCard M
        (appendLast (ltPairEquivPowersetCardTwo p))
        (appendLast (ltPairEquivPowersetCardTwo q))).det =
      M p.1.2.castSucc q.1.1.castSucc + M p.1.1.castSucc q.1.2.castSucc -
        M p.1.1.castSucc q.1.1.castSucc - M p.1.2.castSucc q.1.2.castSucc := by
  rw [det_submatrixCard_appendLast_pair M p.2 q.2, det_fin_three]
  simp [hM0, hMrow, hMcol]
  ring

/-- **Example 2.4**: When both `A` and `B` vanish at `(Fin.last n, Fin.last n)` and have `1` in
every remaining entry of the last row and last column, the `(p, q)` entry of
`doubleSylvester 2 A B` under `ltPairEquivPowersetCardTwo` factors into the product of four-term
differences. -/
theorem doubleSylvester_two_border_ones_apply {n : ℕ} {R : Type*} [CommRing R]
    (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (hA : A (Fin.last n) (Fin.last n) = 0) (hB : B (Fin.last n) (Fin.last n) = 0)
    (hborder : ∀ r : Fin n,
      A (Fin.last n) r.castSucc = 1 ∧ A r.castSucc (Fin.last n) = 1 ∧
        B (Fin.last n) r.castSucc = 1 ∧ B r.castSucc (Fin.last n) = 1)
    (p q : {p : Fin n × Fin n // p.1 < p.2}) :
    doubleSylvester 2 A B (ltPairEquivPowersetCardTwo p) (ltPairEquivPowersetCardTwo q) =
      (A p.1.2.castSucc q.1.1.castSucc + A p.1.1.castSucc q.1.2.castSucc -
          A p.1.1.castSucc q.1.1.castSucc - A p.1.2.castSucc q.1.2.castSucc) *
        (B p.1.2.castSucc q.1.1.castSucc + B p.1.1.castSucc q.1.2.castSucc -
          B p.1.1.castSucc q.1.1.castSucc - B p.1.2.castSucc q.1.2.castSucc) := by
  rw [doubleSylvester_apply,
    det_submatrixCard_appendLast_pair_border_ones A hA
      (fun r ↦ (hborder r).1) (fun r ↦ (hborder r).2.1) p q,
    det_submatrixCard_appendLast_pair_border_ones B hB
      (fun r ↦ (hborder r).2.2.1) (fun r ↦ (hborder r).2.2.2) p q]

/-- **Example 2.4**: For `2 ≤ n`, if `A` and `B` vanish at `(Fin.last n, Fin.last n)` and have `1`
in all other entries of the last row and last column, then `A.det * B.det` divides the determinant
of the `{p : Fin n × Fin n // p.1 < p.2}`-indexed matrix of four-term bilinear products. -/
theorem det_mul_det_dvd_det_doubleSylvester_two_border_ones {n : ℕ} {R : Type*} [CommRing R]
    (hn : 2 ≤ n) (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (hA : A (Fin.last n) (Fin.last n) = 0) (hB : B (Fin.last n) (Fin.last n) = 0)
    (hborder : ∀ r : Fin n,
      A (Fin.last n) r.castSucc = 1 ∧ A r.castSucc (Fin.last n) = 1 ∧
        B (Fin.last n) r.castSucc = 1 ∧ B r.castSucc (Fin.last n) = 1) :
    A.det * B.det ∣
      (Matrix.of fun p q : {p : Fin n × Fin n // p.1 < p.2} ↦
        (A p.1.2.castSucc q.1.1.castSucc + A p.1.1.castSucc q.1.2.castSucc -
            A p.1.1.castSucc q.1.1.castSucc - A p.1.2.castSucc q.1.2.castSucc) *
          (B p.1.2.castSucc q.1.1.castSucc + B p.1.1.castSucc q.1.2.castSucc -
            B p.1.1.castSucc q.1.1.castSucc - B p.1.2.castSucc q.1.2.castSucc)).det := by
  have hmat :
      (Matrix.of fun p q : {p : Fin n × Fin n // p.1 < p.2} ↦
        (A p.1.2.castSucc q.1.1.castSucc + A p.1.1.castSucc q.1.2.castSucc -
            A p.1.1.castSucc q.1.1.castSucc - A p.1.2.castSucc q.1.2.castSucc) *
          (B p.1.2.castSucc q.1.1.castSucc + B p.1.1.castSucc q.1.2.castSucc -
            B p.1.1.castSucc q.1.1.castSucc - B p.1.2.castSucc q.1.2.castSucc)) =
        (doubleSylvester 2 A B).submatrix ltPairEquivPowersetCardTwo
          ltPairEquivPowersetCardTwo := by
    ext p q
    rw [of_apply, submatrix_apply,
      doubleSylvester_two_border_ones_apply A B hA hB hborder p q]
  rw [hmat, det_submatrix_equiv_self ltPairEquivPowersetCardTwo]
  exact det_mul_det_dvd_det_doubleSylvester hn A B hA hB

/-- Concrete `4 × 4` integer non-vacuity witness for the border-ones `k = 2` double Sylvester
divisibility: `A` with interior diagonal `(1, 2, 3)` and `B` with interior diagonal `(1, 1, 2)`
have `A.det = -11`, `B.det = -5`, and `(doubleSylvester 2 A B).det = 825`, divisible by
`A.det * B.det`. -/
theorem doubleSylvester_fin_four_border_ones_witness :
    let A : Matrix (Fin 4) (Fin 4) ℤ :=
      Matrix.of fun i j ↦
        if i = Fin.last 3 ∧ j = Fin.last 3 then 0
        else if i = Fin.last 3 ∨ j = Fin.last 3 then 1
        else if i = j then ![1, 2, 3, 0] i else 0
    let B : Matrix (Fin 4) (Fin 4) ℤ :=
      Matrix.of fun i j ↦
        if i = Fin.last 3 ∧ j = Fin.last 3 then 0
        else if i = Fin.last 3 ∨ j = Fin.last 3 then 1
        else if i = j then ![1, 1, 2, 0] i else 0
    A (Fin.last 3) (Fin.last 3) = 0 ∧ B (Fin.last 3) (Fin.last 3) = 0 ∧
      (∀ r : Fin 3,
        A (Fin.last 3) r.castSucc = 1 ∧ A r.castSucc (Fin.last 3) = 1 ∧
        B (Fin.last 3) r.castSucc = 1 ∧ B r.castSucc (Fin.last 3) = 1) ∧
      A.det = -11 ∧ B.det = -5 ∧ (doubleSylvester 2 A B).det = 825 ∧
      A.det * B.det ∣ (doubleSylvester 2 A B).det := by
  intro A B
  have hA0 : A (Fin.last 3) (Fin.last 3) = 0 := by simp [A]
  have hB0 : B (Fin.last 3) (Fin.last 3) = 0 := by simp [B]
  have hborder : ∀ r : Fin 3,
      A (Fin.last 3) r.castSucc = 1 ∧ A r.castSucc (Fin.last 3) = 1 ∧
      B (Fin.last 3) r.castSucc = 1 ∧ B r.castSucc (Fin.last 3) = 1 := by
    intro r
    fin_cases r <;> simp [A, B]
  have hAdet : A.det = -11 := by
    rw [det_succ_row_zero, Fin.sum_univ_four]
    simp [det_fin_three, A, Fin.succAbove]
  have hBdet : B.det = -5 := by
    rw [det_succ_row_zero, Fin.sum_univ_four]
    simp [det_fin_three, B, Fin.succAbove]
  let p0 : {p : Fin 3 × Fin 3 // p.1 < p.2} := ⟨(0, 1), by decide⟩
  let p1 : {p : Fin 3 × Fin 3 // p.1 < p.2} := ⟨(0, 2), by decide⟩
  let p2 : {p : Fin 3 × Fin 3 // p.1 < p.2} := ⟨(1, 2), by decide⟩
  let e : Fin 3 ≃ {p : Fin 3 × Fin 3 // p.1 < p.2} :=
    { toFun := ![p0, p1, p2]
      invFun := fun p ↦ if p.1.1 = 0 then (if p.1.2 = 1 then 0 else 1) else 2
      left_inv := fun x ↦ by fin_cases x <;> decide
      right_inv := fun p ↦ by
        rcases p with ⟨⟨i, j⟩, hij⟩
        fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp [p0, p1, p2] }
  have hWdet : (doubleSylvester 2 A B).det = 825 := by
    rw [← det_submatrix_equiv_self (e.trans ltPairEquivPowersetCardTwo)
      (doubleSylvester 2 A B), det_fin_three]
    simp only [submatrix_apply, Equiv.trans_apply,
      doubleSylvester_two_border_ones_apply A B hA0 hB0 hborder]
    simp [e, p0, p1, p2, A, B]
  refine ⟨hA0, hB0, hborder, hAdet, hBdet, hWdet, ?_⟩
  rw [hAdet, hBdet, hWdet]
  exact ⟨15, by norm_num⟩

/-- Sharpness witness showing that the condition `B (Fin.last n) (Fin.last n) = 0` cannot be
omitted from one-sided double Sylvester divisibility: there exist `3 × 3` integer matrices `A` and
`B` with `B (Fin.last 2) (Fin.last 2) ≠ 0` such that `A.det` does not divide
`(doubleSylvester 1 A B).det`. -/
theorem exists_not_det_dvd_doubleSylvester_of_right_last_ne_zero :
    ∃ (A B : Matrix (Fin 3) (Fin 3) ℤ),
      B (Fin.last 2) (Fin.last 2) ≠ 0 ∧ ¬ A.det ∣ (doubleSylvester 1 A B).det := by
  let A : Matrix (Fin 3) (Fin 3) ℤ :=
    Matrix.of fun i j ↦
      if i = 0 then ![2, 0, 1] j else if i = 1 then ![0, 2, 1] j else ![1, 1, 3] j
  let B : Matrix (Fin 3) (Fin 3) ℤ :=
    Matrix.of fun i j ↦
      if i = 0 then ![1, 1, 0] j else if i = 1 then ![0, 1, 0] j else ![0, 0, 1] j
  refine ⟨A, B, by simp [B], ?_⟩
  have hAdet : A.det = 8 := by
    rw [det_fin_three]
    simp [A]
  have hWdet : (doubleSylvester 1 A B).det = 25 := by
    rw [← det_submatrix_equiv_self finEquivPowersetCardOne (doubleSylvester 1 A B), det_fin_two]
    simp only [submatrix_apply, doubleSylvester_apply, det_submatrixCard_appendLast_singleton]
    simp [A, B]
  rw [hAdet, hWdet]
  omega

/-- Sharpness witness showing that the condition `A (Fin.last n) (Fin.last n) = 0` cannot be
omitted from two-sided double Sylvester divisibility: there exist `3 × 3` integer matrices `A` and
`B` with `B (Fin.last 2) (Fin.last 2) = 0` and `A (Fin.last 2) (Fin.last 2) ≠ 0` such that
`A.det * B.det` does not divide `(doubleSylvester 1 A B).det`. -/
theorem exists_not_det_mul_dvd_doubleSylvester_of_left_last_ne_zero :
    ∃ (A B : Matrix (Fin 3) (Fin 3) ℤ),
      B (Fin.last 2) (Fin.last 2) = 0 ∧ A (Fin.last 2) (Fin.last 2) ≠ 0 ∧
        ¬ A.det * B.det ∣ (doubleSylvester 1 A B).det := by
  let A : Matrix (Fin 3) (Fin 3) ℤ :=
    Matrix.of fun i j ↦
      if i = 0 then ![1, 0, 1] j else if i = 1 then ![0, 1, 2] j else ![1, 1, 1] j
  let B : Matrix (Fin 3) (Fin 3) ℤ :=
    Matrix.of fun i j ↦
      if i = 0 then ![2, 0, 1] j else if i = 1 then ![0, 2, 1] j else ![1, 1, 0] j
  refine ⟨A, B, by simp [B], by simp [A], ?_⟩
  have hAdet : A.det = -2 := by
    rw [det_fin_three]
    simp [A]
  have hBdet : B.det = -4 := by
    rw [det_fin_three]
    simp [B]
  have hWdet : (doubleSylvester 1 A B).det = -2 := by
    rw [← det_submatrix_equiv_self finEquivPowersetCardOne (doubleSylvester 1 A B), det_fin_two]
    simp only [submatrix_apply, doubleSylvester_apply, det_submatrixCard_appendLast_singleton]
    simp [A, B]
  rw [hAdet, hBdet, hWdet]
  norm_num

end MatrixExamples

end Papers.arxiv_1901_11109

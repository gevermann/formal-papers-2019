/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1902_09354.Preliminaries

import Papers.arxiv_1902_09354.Perturbation
import Papers.arxiv_1902_09354.OrderFour
import Papers.arxiv_1902_09354.RealAndPositive

/-!
# Concrete Centrosymmetric Realizations, Examples, and Non-Vacuity Witnesses

Section 4 examples, SJC diagonal-nonnegativity counterexample, and non-degenerate intended-domain
non-vacuity witnesses for *Centrosymmetric nonnegative realization of spectra* (Ana I. Julio,
Oscar Rojo, Ricardo L. Soto, `arXiv:1902.09354v1`):

1. **Ten-by-ten Suleimanova example (`main.tex:1502–1608`)**: explicit `10 × 10` entrywise
   nonnegative centrosymmetric real matrix with constant row sum `20` realizing
   `{20, -1, -2, -3, -2 + 2i, -2 - 2i, -3 + i, -3 - i, -1 + i, -1 - i}`, proved via the
   Cantoni–Butler even block decomposition and Brauer's rank-one shift (without `5 × 5` or `10 × 10`
   determinant expansions).
2. **Eight-by-eight Rado perturbation example (`main.tex:1610–1684`)**: explicit `8 × 8` entrywise
   nonnegative centrosymmetric real matrix realizing
   `{10, 3, 1 + i, 1 - i, -2 + 2i, -2 - 2i, -2 + 2i, -2 - 2i}`, proved via Rado's rank-four
   perturbation and Cantoni–Butler reduction on the `4 × 4` core matrix (without `8 × 8` determinant
   expansions), together with an explicit instantiation of the even-order centrosymmetric Rado
   perturbation theorem and order-four complex prescribed-diagonal theorem.
3. **SJC diagonal-nonnegativity counterexample (`main.tex:281`)**: concrete `3 × 3` witness
   `Papers.arxiv_1902_09354.sjc_omega_nonneg_counterexample` showing necessity of `∀ i, 0 ≤ ω i`
   in .
4. **Intended-domain non-vacuity witnesses**: concrete `Fin 4`, `Fin 7`, and `Fin 8` instantiations
   verifying joint hypothesis satisfiability for the positive realization theorem, the even- and
   odd-order centrosymmetric Rado perturbation theorems, the `n = 4` real NIEP equivalence
   (nontrivial two-negative-eigenvalue branch), and the `n = 4` real and complex prescribed-diagonal
   realization theorems.

## Main declarations

* `Papers.arxiv_1902_09354.example4_1Matrix`, `Papers.arxiv_1902_09354.example4_1Matrix_def`,
  `Papers.arxiv_1902_09354.example4_1Spectrum`,
  `Papers.arxiv_1902_09354.example4_1Spectrum_def`,
  `Papers.arxiv_1902_09354.example4_1_spec`.
* `Papers.arxiv_1902_09354.example4_2Matrix`, `Papers.arxiv_1902_09354.example4_2Matrix_def`,
  `Papers.arxiv_1902_09354.example4_2Spectrum`,
  `Papers.arxiv_1902_09354.example4_2Spectrum_def`,
  `Papers.arxiv_1902_09354.example4_2_spec`,
  `Papers.arxiv_1902_09354.example4_2_via_even_partition`.
* `Papers.arxiv_1902_09354.sjc_omega_nonneg_counterexample`.
* `Papers.arxiv_1902_09354.thm3_2_fin_four_pos_witness`,
  `Papers.arxiv_1902_09354.thm3_5_odd_partition_fin_seven_witness`,
  `Papers.arxiv_1902_09354.thm3_6_fin_four_real_witness`,
  `Papers.arxiv_1902_09354.thm3_7_fin_four_real_diag_witness`.

## Source correspondence

Corresponds to Section 4 (`main.tex:1501–1684`) and  (`main.tex:281`) of
`main.tex` (`arXiv:1902.09354v1`):
* `10 × 10` Suleimanova realization (`main.tex:1502–1608`):
  `Papers.arxiv_1902_09354.example4_1Matrix`,
  `Papers.arxiv_1902_09354.example4_1Spectrum`, `Papers.arxiv_1902_09354.example4_1_spec`.
* `8 × 8` Rado perturbation realization (`main.tex:1610–1684`):
  `Papers.arxiv_1902_09354.example4_2Matrix`,
  `Papers.arxiv_1902_09354.example4_2Spectrum`, `Papers.arxiv_1902_09354.example4_2_spec`,
  `Papers.arxiv_1902_09354.example4_2_via_even_partition`.
*  (`main.tex:281`) sharpness counterexample:
  `Papers.arxiv_1902_09354.sjc_omega_nonneg_counterexample`.
* Section 3 non-vacuity witnesses:
  `Papers.arxiv_1902_09354.thm3_2_fin_four_pos_witness`,
  `Papers.arxiv_1902_09354.thm3_5_odd_partition_fin_seven_witness`,
  `Papers.arxiv_1902_09354.thm3_6_fin_four_real_witness`,
  `Papers.arxiv_1902_09354.thm3_7_fin_four_real_diag_witness`.

## Formalization Notes

*  (`main.tex:281`, `arXiv:1902.09354v1`): the stated equivalence omits the diagonal
  nonnegativity hypothesis `∀ i, 0 ≤ ω i`, as demonstrated by
  `Papers.arxiv_1902_09354.sjc_omega_nonneg_counterexample`.
-/

@[expose] public section

open Matrix Polynomial Papers.arxiv_1902_09354

/-! ### 1. Private spectral and block helpers -/

section Helpers

private lemma charpoly_map_ofReal {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    (M.map Complex.ofReal).charpoly = M.charpoly.map Complex.ofRealHom :=
  charpoly_map M Complex.ofRealHom

private lemma suleimanovaRotBlock_apply_00 (p : ℝ × ℝ) : suleimanovaRotBlock p 0 0 = p.1 := rfl
private lemma suleimanovaRotBlock_apply_01 (p : ℝ × ℝ) : suleimanovaRotBlock p 0 1 = -p.2 := rfl
private lemma suleimanovaRotBlock_apply_10 (p : ℝ × ℝ) : suleimanovaRotBlock p 1 0 = p.2 := rfl
private lemma suleimanovaRotBlock_apply_11 (p : ℝ × ℝ) : suleimanovaRotBlock p 1 1 = p.1 := rfl

private lemma charpoly_suleimanovaRotBlock_map_ofReal (p : ℝ × ℝ) :
    ((suleimanovaRotBlock p).map Complex.ofReal).charpoly =
      (Polynomial.X - Polynomial.C ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) *
        (Polynomial.X - Polynomial.C ((p.1 : ℂ) - (p.2 : ℂ) * Complex.I)) := by
  rw [charpoly_fin_two]
  have htr : ((suleimanovaRotBlock p).map Complex.ofReal).trace = 2 * (p.1 : ℂ) := by
    rw [trace_fin_two]
    simp [suleimanovaRotBlock_apply_00, suleimanovaRotBlock_apply_11]
    ring
  have hdet : ((suleimanovaRotBlock p).map Complex.ofReal).det =
      (p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2 := by
    rw [det_fin_two]
    simp [suleimanovaRotBlock_apply_00, suleimanovaRotBlock_apply_01,
      suleimanovaRotBlock_apply_10, suleimanovaRotBlock_apply_11]
    ring
  have hI2 : (Polynomial.C Complex.I) ^ 2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  rw [htr, hdet, Polynomial.C_mul, Polynomial.C_add, Polynomial.C_pow, Polynomial.C_pow,
    map_ofNat, Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul]
  calc
    Polynomial.X ^ 2 - 2 * Polynomial.C (p.1 : ℂ) * Polynomial.X +
        (Polynomial.C (p.1 : ℂ) ^ 2 + Polynomial.C (p.2 : ℂ) ^ 2)
      = Polynomial.X ^ 2 - 2 * Polynomial.C (p.1 : ℂ) * Polynomial.X +
          (Polynomial.C (p.1 : ℂ) ^ 2 - Polynomial.C (p.2 : ℂ) ^ 2 * (-1)) := by ring
    _ = _ := by rw [← hI2]; ring

private lemma roots_suleimanovaRotBlock_map_ofReal (p : ℝ × ℝ) :
    ((suleimanovaRotBlock p).map Complex.ofReal).charpoly.roots =
      {((p.1 : ℂ) + (p.2 : ℂ) * Complex.I), (p.1 : ℂ) - (p.2 : ℂ) * Complex.I} := by
  rw [charpoly_suleimanovaRotBlock_map_ofReal, Polynomial.roots_mul
    (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  simp [Multiset.insert_eq_cons]

private lemma charpoly_fin_one_map_ofReal (c : ℝ) :
    ((Matrix.of fun _ _ : Fin 1 ↦ c).map Complex.ofReal).charpoly =
      Polynomial.X - Polynomial.C (c : ℂ) := by
  rw [charpoly, charmatrix, Matrix.det_unique]
  simp

private lemma roots_fin_one_map_ofReal (c : ℝ) :
    ((Matrix.of fun _ _ : Fin 1 ↦ c).map Complex.ofReal).charpoly.roots = {(c : ℂ)} := by
  rw [charpoly_fin_one_map_ofReal, Polynomial.roots_X_sub_C]

private lemma roots_fin_two_of_eq {a b c d : ℝ} {r₁ r₂ : ℂ}
    (hpoly : Polynomial.X ^ 2 - Polynomial.C ((a + d : ℝ) : ℂ) * Polynomial.X +
        Polynomial.C ((a * d - b * c : ℝ) : ℂ) =
      (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂)) :
    ((Matrix.of ![![a, b], ![c, d]]).map Complex.ofReal).charpoly.roots = {r₁, r₂} := by
  have htr : ((Matrix.of ![![a, b], ![c, d]]).map Complex.ofReal).trace = ((a + d : ℝ) : ℂ) := by
    rw [trace_fin_two]
    simp
  have hdet : ((Matrix.of ![![a, b], ![c, d]]).map Complex.ofReal).det =
      ((a * d - b * c : ℝ) : ℂ) := by
    rw [det_fin_two]
    simp
  rw [charpoly_fin_two, htr, hdet, hpoly, Polynomial.roots_mul
    (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  simp [Multiset.insert_eq_cons]

private lemma roots_map_ofReal_mul {α β γ : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (M : Matrix α α ℝ) (A : Matrix β β ℝ) (B : Matrix γ γ ℝ)
    (hchar : M.charpoly = A.charpoly * B.charpoly) :
    (M.map Complex.ofReal).charpoly.roots =
      (A.map Complex.ofReal).charpoly.roots + (B.map Complex.ofReal).charpoly.roots := by
  have hM : (M.map Complex.ofReal).charpoly =
      (A.map Complex.ofReal).charpoly * (B.map Complex.ofReal).charpoly := by
    rw [charpoly_map_ofReal, hchar, Polynomial.map_mul, ← charpoly_map_ofReal,
      ← charpoly_map_ofReal]
  have hne : (A.map Complex.ofReal).charpoly * (B.map Complex.ofReal).charpoly ≠ 0 :=
    mul_ne_zero (charpoly_monic _).ne_zero (charpoly_monic _).ne_zero
  rw [hM, Polynomial.roots_mul hne]

private lemma charpoly_fin_three_eq {K : Type*} [CommRing K] (A : Matrix (Fin 3) (Fin 3) K) :
    A.charpoly =
      (Polynomial.X - Polynomial.C (A 0 0)) *
        ((Polynomial.X - Polynomial.C (A 1 1)) * (Polynomial.X - Polynomial.C (A 2 2)) -
          Polynomial.C (A 1 2 * A 2 1)) -
      Polynomial.C (A 0 1) *
        (Polynomial.C (A 1 0) * (Polynomial.X - Polynomial.C (A 2 2)) +
          Polynomial.C (A 1 2 * A 2 0)) -
      Polynomial.C (A 0 2) *
        (Polynomial.C (A 1 0 * A 2 1) +
          Polynomial.C (A 2 0) * (Polynomial.X - Polynomial.C (A 1 1))) := by
  rw [charpoly, det_fin_three]
  simp only [charmatrix_apply_eq, charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 3) ≠ 1),
    charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 3) ≠ 2),
    charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 3) ≠ 0),
    charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 3) ≠ 2),
    charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 3) ≠ 0),
    charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 3) ≠ 1), map_mul]
  ring

private lemma roots_of_fromBlocks_zero₁₂_reindex {α β γ : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (M : Matrix γ γ ℝ) (e : α ⊕ β ≃ γ) (A : Matrix α α ℝ) (B : Matrix β β ℝ)
    (C : Matrix β α ℝ) (hM : M = (fromBlocks A 0 C B).reindex e e) :
    (M.map Complex.ofReal).charpoly.roots =
      (A.map Complex.ofReal).charpoly.roots + (B.map Complex.ofReal).charpoly.roots := by
  refine roots_map_ofReal_mul M A B ?_
  rw [hM, charpoly_reindex, charpoly_fromBlocks_zero₁₂]

private lemma sum_univ_ten (f : Fin 10 → ℝ) :
    ∑ i : Fin 10, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  rw [Finset.sum_fin_eq_sum_range]
  simp [Finset.sum_range_succ]

end Helpers

/-! ### 2. Concrete 10 × 10 Centrosymmetric Realization (Example 4.1) -/

section Example4_1

/-- Explicit `10 × 10` entrywise nonnegative centrosymmetric real matrix realizing
`Papers.arxiv_1902_09354.example4_1Spectrum`. -/
noncomputable def Papers.arxiv_1902_09354.example4_1Matrix : Matrix (Fin 10) (Fin 10) ℝ :=
  (1 / 10 : ℝ) • Matrix.of ![
    ![2, 22, 27, 17, 17, 17, 17, 27, 22, 32],
    ![22, 2, 22, 17, 17, 17, 17, 32, 32, 22],
    ![27, 27, 2, 17, 17, 17, 17, 32, 17, 27],
    ![37, 22, 27, 2, 2, 12, 12, 27, 22, 37],
    ![17, 22, 27, 32, 2, 12, 22, 27, 22, 17],
    ![17, 22, 27, 22, 12, 2, 32, 27, 22, 17],
    ![37, 22, 27, 12, 12, 2, 2, 27, 22, 37],
    ![27, 17, 32, 17, 17, 17, 17, 2, 27, 27],
    ![22, 32, 32, 17, 17, 17, 17, 22, 2, 22],
    ![32, 22, 27, 17, 17, 17, 17, 27, 22, 2]
  ]

/-- Definitional expansion of `Papers.arxiv_1902_09354.example4_1Matrix`. -/
theorem Papers.arxiv_1902_09354.example4_1Matrix_def :
    Papers.arxiv_1902_09354.example4_1Matrix =
      (1 / 10 : ℝ) • Matrix.of ![
        ![2, 22, 27, 17, 17, 17, 17, 27, 22, 32],
        ![22, 2, 22, 17, 17, 17, 17, 32, 32, 22],
        ![27, 27, 2, 17, 17, 17, 17, 32, 17, 27],
        ![37, 22, 27, 2, 2, 12, 12, 27, 22, 37],
        ![17, 22, 27, 32, 2, 12, 22, 27, 22, 17],
        ![17, 22, 27, 22, 12, 2, 32, 27, 22, 17],
        ![37, 22, 27, 12, 12, 2, 2, 27, 22, 37],
        ![27, 17, 32, 17, 17, 17, 17, 2, 27, 27],
        ![22, 32, 32, 17, 17, 17, 17, 22, 2, 22],
        ![32, 22, 27, 17, 17, 17, 17, 27, 22, 2]
      ] :=
  rfl

/-- Target `10`-element complex spectrum
`{20, -1, -2, -3, -2 + 2i, -2 - 2i, -3 + i, -3 - i, -1 + i, -1 - i}` realized by
`Papers.arxiv_1902_09354.example4_1Matrix`. -/
noncomputable def Papers.arxiv_1902_09354.example4_1Spectrum : Multiset ℂ :=
  {(20 : ℂ), -1, -2, -3, -2 + 2 * Complex.I, -2 - 2 * Complex.I,
    -3 + Complex.I, -3 - Complex.I, -1 + Complex.I, -1 - Complex.I}

/-- Definitional expansion of `Papers.arxiv_1902_09354.example4_1Spectrum`. -/
theorem Papers.arxiv_1902_09354.example4_1Spectrum_def :
    Papers.arxiv_1902_09354.example4_1Spectrum =
      {(20 : ℂ), -1, -2, -3, -2 + 2 * Complex.I, -2 - 2 * Complex.I,
        -3 + Complex.I, -3 - Complex.I, -1 + Complex.I, -1 - Complex.I} :=
  rfl

private noncomputable def ex4_1A5 : Matrix (Fin 5) (Fin 5) ℝ :=
  (1 / 2 : ℝ) • Matrix.of ![
    ![0, 4, 5, 3, 3],
    ![4, 0, 4, 3, 3],
    ![5, 5, 0, 3, 3],
    ![7, 4, 5, 0, 0],
    ![3, 4, 5, 6, 0]
  ]

private noncomputable def ex4_1B5 : Matrix (Fin 5) (Fin 5) ℝ :=
  (1 / 2 : ℝ) • Matrix.of ![
    ![3, 4, 5, 4, 2],
    ![7, 4, 5, 2, 2],
    ![5, 3, 6, 3, 3],
    ![4, 6, 6, 3, 3],
    ![6, 4, 5, 3, 3]
  ]

private lemma ex4_1_quadrant_inl_inl (i j : Fin 5) :
    Papers.arxiv_1902_09354.example4_1Matrix ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ =
      ex4_1A5 i j + (1 / 5 : ℝ) := by
  fin_cases i <;> fin_cases j <;>
    simp only [Papers.arxiv_1902_09354.example4_1Matrix_def, ex4_1A5, Matrix.smul_apply,
      smul_eq_mul, Matrix.of_apply] <;> norm_num

private lemma ex4_1_quadrant_inl_inr (i j : Fin 5) :
    Papers.arxiv_1902_09354.example4_1Matrix ⟨i.1, by omega⟩ ⟨5 + j.1, by omega⟩ =
      ex4_1B5 i.rev j.rev + (1 / 5 : ℝ) := by
  fin_cases i <;> fin_cases j <;>
    simp only [Papers.arxiv_1902_09354.example4_1Matrix_def, ex4_1B5, Matrix.smul_apply,
      smul_eq_mul, Matrix.of_apply, Fin.rev] <;> norm_num

private lemma ex4_1_quadrant_inr_inl (i j : Fin 5) :
    Papers.arxiv_1902_09354.example4_1Matrix ⟨5 + i.1, by omega⟩ ⟨j.1, by omega⟩ =
      ex4_1B5 i j + (1 / 5 : ℝ) := by
  fin_cases i <;> fin_cases j <;>
    simp only [Papers.arxiv_1902_09354.example4_1Matrix_def, ex4_1B5, Matrix.smul_apply,
      smul_eq_mul, Matrix.of_apply] <;> norm_num

private lemma ex4_1_quadrant_inr_inr (i j : Fin 5) :
    Papers.arxiv_1902_09354.example4_1Matrix ⟨5 + i.1, by omega⟩ ⟨5 + j.1, by omega⟩ =
      ex4_1A5 i.rev j.rev + (1 / 5 : ℝ) := by
  fin_cases i <;> fin_cases j <;>
    simp only [Papers.arxiv_1902_09354.example4_1Matrix_def, ex4_1A5, Matrix.smul_apply,
      smul_eq_mul, Matrix.of_apply, Fin.rev] <;> norm_num

private lemma ex4_1_eq_centrosymEvenBlock_add :
    Papers.arxiv_1902_09354.example4_1Matrix =
      centrosymEvenBlock ex4_1A5 ex4_1B5 +
        vecMulVec (fun _ : Fin 10 ↦ (1 : ℝ)) (fun _ : Fin 10 ↦ (1 / 5 : ℝ)) := by
  have hinl : ∀ k : Fin 5, centrosymEvenEquiv 5 (Sum.inl k) = ⟨k.1, by omega⟩ :=
    fun _ ↦ Fin.ext rfl
  have hinr : ∀ k : Fin 5, centrosymEvenEquiv 5 (Sum.inr k) = ⟨5 + k.1, by omega⟩ :=
    fun _ ↦ Fin.ext rfl
  ext u v
  obtain ⟨u, rfl⟩ := (centrosymEvenEquiv 5).surjective u
  obtain ⟨v, rfl⟩ := (centrosymEvenEquiv 5).surjective v
  rcases u with i | i <;> rcases v with j | j
  · rw [Matrix.add_apply, centrosymEvenBlock_apply_inl_inl, vecMulVec_apply, hinl, hinl]
    simpa using ex4_1_quadrant_inl_inl i j
  · rw [Matrix.add_apply, centrosymEvenBlock_apply_inl_inr, vecMulVec_apply, hinl, hinr]
    simpa using ex4_1_quadrant_inl_inr i j
  · rw [Matrix.add_apply, centrosymEvenBlock_apply_inr_inl, vecMulVec_apply, hinr, hinl]
    simpa using ex4_1_quadrant_inr_inl i j
  · rw [Matrix.add_apply, centrosymEvenBlock_apply_inr_inr, vecMulVec_apply, hinr, hinr]
    simpa using ex4_1_quadrant_inr_inr i j

private lemma ex4_1_M1_roots :
    let M₁ : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of ![
      ![3, 4, 5, 3, 3],
      ![4, 3, 5, 3, 3],
      ![5, 4, 3, 3, 3],
      ![7, 4, 5, 1, 1],
      ![3, 4, 5, 5, 1]
    ]
    (M₁.map Complex.ofReal).charpoly.roots =
      {(18 : ℂ), -1, -2, -2 + 2 * Complex.I, -2 - 2 * Complex.I} := by
  intro M₁
  let M₀ : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of ![
    ![0, 0, 0, 0, 0],
    ![1, -1, 0, 0, 0],
    ![2, 0, -2, 0, 0],
    ![4, 0, 0, -2, -2],
    ![0, 0, 0, 2, -2]
  ]
  have hM₁_eq : M₁ = M₀ + vecMulVec (fun _ : Fin 5 ↦ 1) ![3, 4, 5, 3, 3] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M₁, M₀] <;> norm_num
  have hM₀_mulVec : M₀ *ᵥ (fun _ : Fin 5 ↦ (1 : ℝ)) = (0 : ℝ) • (fun _ : Fin 5 ↦ 1) := by
    ext i
    fin_cases i <;> simp [M₀, mulVec, dotProduct, Fin.sum_univ_five]; norm_num
  let e₀₁ : Fin 1 ⊕ Fin 2 ≃ Fin 3 := finSumFinEquiv
  let e₀₂ : Fin 1 ⊕ Fin 3 ≃ Fin 4 := finSumFinEquiv
  let e₀ : Fin 1 ⊕ Fin 4 ≃ Fin 5 := finSumFinEquiv
  let K₂ : Matrix (Fin 2) (Fin 2) ℝ := suleimanovaRotBlock (-2, 2)
  let K₃ : Matrix (Fin 3) (Fin 3) ℝ :=
    (fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ (-2 : ℝ)) 0 0 K₂).reindex e₀₁ e₀₁
  let K₄ : Matrix (Fin 4) (Fin 4) ℝ :=
    (fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ (-1 : ℝ)) 0 0 K₃).reindex e₀₂ e₀₂
  let C₄ : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of ![
    ![1], ![2], ![4], ![0]
  ]
  have hK₃_mat : K₃ = Matrix.of ![![-2, 0, 0], ![0, -2, -2], ![0, 2, -2]] := by
    have h1_inl : ∀ k : Fin 1, e₀₁ (Sum.inl k) = ⟨k.1, by omega⟩ := fun _ ↦ Fin.ext rfl
    have h1_inr : ∀ k : Fin 2, e₀₁ (Sum.inr k) = ⟨1 + k.1, by omega⟩ := fun _ ↦ Fin.ext rfl
    ext u v
    obtain ⟨u, rfl⟩ := e₀₁.surjective u
    obtain ⟨v, rfl⟩ := e₀₁.surjective v
    dsimp only [K₃]
    rcases u with a | i <;> rcases v with b | j
    · rw [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        fromBlocks_apply₁₁, h1_inl, h1_inl]
      fin_cases a; fin_cases b; rfl
    · rw [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        fromBlocks_apply₁₂, Matrix.zero_apply, h1_inl, h1_inr]
      fin_cases a; fin_cases j <;> rfl
    · rw [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        fromBlocks_apply₂₁, Matrix.zero_apply, h1_inr, h1_inl]
      fin_cases i <;> fin_cases b <;> rfl
    · rw [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        fromBlocks_apply₂₂, h1_inr, h1_inr]
      fin_cases i <;> fin_cases j <;>
        simp [K₂, suleimanovaRotBlock_apply_00, suleimanovaRotBlock_apply_01,
          suleimanovaRotBlock_apply_10, suleimanovaRotBlock_apply_11]
  have hK₄_mat : K₄ = Matrix.of ![
      ![-1, 0, 0, 0],
      ![0, -2, 0, 0],
      ![0, 0, -2, -2],
      ![0, 0, 2, -2]
    ] := by
    have h2_inl : ∀ k : Fin 1, e₀₂ (Sum.inl k) = ⟨k.1, by omega⟩ := fun _ ↦ Fin.ext rfl
    have h2_inr : ∀ k : Fin 3, e₀₂ (Sum.inr k) = ⟨1 + k.1, by omega⟩ := fun _ ↦ Fin.ext rfl
    ext u v
    obtain ⟨u, rfl⟩ := e₀₂.surjective u
    obtain ⟨v, rfl⟩ := e₀₂.surjective v
    dsimp only [K₄]
    rcases u with a | i <;> rcases v with b | j
    · rw [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        fromBlocks_apply₁₁, h2_inl, h2_inl]
      fin_cases a; fin_cases b; rfl
    · rw [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        fromBlocks_apply₁₂, Matrix.zero_apply, h2_inl, h2_inr]
      fin_cases a; fin_cases j <;> rfl
    · rw [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        fromBlocks_apply₂₁, Matrix.zero_apply, h2_inr, h2_inl]
      fin_cases i <;> fin_cases b <;> rfl
    · rw [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        fromBlocks_apply₂₂, hK₃_mat, h2_inr, h2_inr]
      fin_cases i <;> fin_cases j <;> rfl
  have hM₀_blk : M₀ = (fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ (0 : ℝ)) 0 C₄ K₄).reindex e₀ e₀ := by
    have h0_inl : ∀ k : Fin 1, e₀ (Sum.inl k) = ⟨k.1, by omega⟩ := fun _ ↦ Fin.ext rfl
    have h0_inr : ∀ k : Fin 4, e₀ (Sum.inr k) = ⟨1 + k.1, by omega⟩ := fun _ ↦ Fin.ext rfl
    ext u v
    obtain ⟨u, rfl⟩ := e₀.surjective u
    obtain ⟨v, rfl⟩ := e₀.surjective v
    rcases u with a | i <;> rcases v with b | j
    · rw [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        fromBlocks_apply₁₁, h0_inl, h0_inl]
      fin_cases a; fin_cases b; rfl
    · rw [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        fromBlocks_apply₁₂, Matrix.zero_apply, h0_inl, h0_inr]
      fin_cases a; fin_cases j <;> rfl
    · rw [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        fromBlocks_apply₂₁, h0_inr, h0_inl]
      fin_cases i <;> fin_cases b <;> rfl
    · rw [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        fromBlocks_apply₂₂, hK₄_mat, h0_inr, h0_inr]
      fin_cases i <;> fin_cases j <;> rfl
  have hK₃ : (K₃.map Complex.ofReal).charpoly.roots =
      {(-2 : ℂ), -2 + 2 * Complex.I, -2 - 2 * Complex.I} := by
    rw [roots_of_fromBlocks_zero₁₂_reindex K₃ e₀₁ _ _ 0 rfl,
      roots_fin_one_map_ofReal (-2), roots_suleimanovaRotBlock_map_ofReal (-2, 2)]
    simp only [Complex.ofReal_neg, Complex.ofReal_ofNat, Multiset.insert_eq_cons,
      ← Multiset.singleton_add]
  have hK₄ : (K₄.map Complex.ofReal).charpoly.roots =
      {(-1 : ℂ), -2, -2 + 2 * Complex.I, -2 - 2 * Complex.I} := by
    rw [roots_of_fromBlocks_zero₁₂_reindex K₄ e₀₂ _ _ 0 rfl,
      roots_fin_one_map_ofReal (-1), hK₃]
    simp only [Complex.ofReal_neg, Complex.ofReal_one, Multiset.insert_eq_cons,
      ← Multiset.singleton_add]
  have hM₀_roots : (M₀.map Complex.ofReal).charpoly.roots =
      (0 : ℂ) ::ₘ {(-1 : ℂ), -2, -2 + 2 * Complex.I, -2 - 2 * Complex.I} := by
    rw [roots_of_fromBlocks_zero₁₂_reindex M₀ e₀ _ _ C₄ hM₀_blk,
      roots_fin_one_map_ofReal 0, hK₄]
    simp only [Complex.ofReal_zero, Multiset.insert_eq_cons, ← Multiset.singleton_add]
  have hv_ne : (fun _ : Fin 5 ↦ (1 : ℝ)) ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 0)
  have hbr := brauer_charpoly_roots_map_ofReal_eq_cons M₀ (fun _ ↦ 1) 0 ![3, 4, 5, 3, 3]
    hv_ne hM₀_mulVec hM₀_roots
  have hdot : ((0 : ℝ) : ℂ) + ↑((fun _ : Fin 5 ↦ (1 : ℝ)) ⬝ᵥ ![3, 4, 5, 3, 3]) = 18 := by
    rw [Complex.ofReal_zero, zero_add]
    norm_cast
    norm_num [dotProduct, Fin.sum_univ_five]
  rw [hM₁_eq, hbr, hdot]
  simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]

private lemma ex4_1_M2_roots :
    let M₂ : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of ![
      ![-3, 0, 0, 0, 0],
      ![0, -3, -1, 0, 0],
      ![0, 1, -3, 0, 0],
      ![0, 0, 0, -1, -1],
      ![0, 0, 0, 1, -1]
    ]
    (M₂.map Complex.ofReal).charpoly.roots =
      {(-3 : ℂ), -3 + Complex.I, -3 - Complex.I, -1 + Complex.I, -1 - Complex.I} := by
  intro M₂
  let e₂₁ : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv
  let e₂ : Fin 1 ⊕ Fin 4 ≃ Fin 5 := finSumFinEquiv
  let K₄ : Matrix (Fin 4) (Fin 4) ℝ :=
    (fromBlocks (suleimanovaRotBlock (-3, 1)) 0 0 (suleimanovaRotBlock (-1, 1))).reindex e₂₁ e₂₁
  have hK₄_mat : K₄ = Matrix.of ![
      ![-3, -1, 0, 0],
      ![1, -3, 0, 0],
      ![0, 0, -1, -1],
      ![0, 0, 1, -1]
    ] := by
    have h21_inl : ∀ k : Fin 2, e₂₁ (Sum.inl k) = ⟨k.1, by omega⟩ := fun _ ↦ Fin.ext rfl
    have h21_inr : ∀ k : Fin 2, e₂₁ (Sum.inr k) = ⟨2 + k.1, by omega⟩ := fun _ ↦ Fin.ext rfl
    ext u v
    obtain ⟨u, rfl⟩ := e₂₁.surjective u
    obtain ⟨v, rfl⟩ := e₂₁.surjective v
    dsimp only [K₄]
    rcases u with i | i <;> rcases v with j | j
    · rw [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        fromBlocks_apply₁₁, h21_inl, h21_inl]
      fin_cases i <;> fin_cases j <;>
        simp [suleimanovaRotBlock_apply_00, suleimanovaRotBlock_apply_01,
          suleimanovaRotBlock_apply_10, suleimanovaRotBlock_apply_11]
    · rw [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        fromBlocks_apply₁₂, Matrix.zero_apply, h21_inl, h21_inr]
      fin_cases i <;> fin_cases j <;> rfl
    · rw [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        fromBlocks_apply₂₁, Matrix.zero_apply, h21_inr, h21_inl]
      fin_cases i <;> fin_cases j <;> rfl
    · rw [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        fromBlocks_apply₂₂, h21_inr, h21_inr]
      fin_cases i <;> fin_cases j <;>
        simp [suleimanovaRotBlock_apply_00, suleimanovaRotBlock_apply_01,
          suleimanovaRotBlock_apply_10, suleimanovaRotBlock_apply_11]
  have hM₂_blk : M₂ = (fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ (-3 : ℝ)) 0 0 K₄).reindex e₂ e₂ := by
    have h2_inl : ∀ k : Fin 1, e₂ (Sum.inl k) = ⟨k.1, by omega⟩ := fun _ ↦ Fin.ext rfl
    have h2_inr : ∀ k : Fin 4, e₂ (Sum.inr k) = ⟨1 + k.1, by omega⟩ := fun _ ↦ Fin.ext rfl
    ext u v
    obtain ⟨u, rfl⟩ := e₂.surjective u
    obtain ⟨v, rfl⟩ := e₂.surjective v
    rcases u with a | i <;> rcases v with b | j
    · rw [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        fromBlocks_apply₁₁, h2_inl, h2_inl]
      fin_cases a; fin_cases b; rfl
    · rw [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        fromBlocks_apply₁₂, Matrix.zero_apply, h2_inl, h2_inr]
      fin_cases a; fin_cases j <;> rfl
    · rw [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        fromBlocks_apply₂₁, Matrix.zero_apply, h2_inr, h2_inl]
      fin_cases i <;> fin_cases b <;> rfl
    · rw [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        fromBlocks_apply₂₂, hK₄_mat, h2_inr, h2_inr]
      fin_cases i <;> fin_cases j <;> rfl
  have hK₄ : (K₄.map Complex.ofReal).charpoly.roots =
      {(-3 + Complex.I : ℂ), -3 - Complex.I, -1 + Complex.I, -1 - Complex.I} := by
    rw [roots_of_fromBlocks_zero₁₂_reindex K₄ e₂₁ _ _ 0 rfl,
      roots_suleimanovaRotBlock_map_ofReal (-3, 1), roots_suleimanovaRotBlock_map_ofReal (-1, 1)]
    simp only [Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat, one_mul,
      Multiset.insert_eq_cons, ← Multiset.singleton_add]
    abel
  rw [roots_of_fromBlocks_zero₁₂_reindex M₂ e₂ _ _ 0 hM₂_blk,
    roots_fin_one_map_ofReal (-3), hK₄]
  simp only [Complex.ofReal_neg, Complex.ofReal_ofNat, Multiset.insert_eq_cons,
    ← Multiset.singleton_add]

/-- Complete verification of the `10 × 10` example:
`Papers.arxiv_1902_09354.example4_1Matrix` is centrosymmetric, entrywise nonnegative, has constant
row sum `20`, and has complex eigenvalue multiset `Papers.arxiv_1902_09354.example4_1Spectrum`. -/
theorem Papers.arxiv_1902_09354.example4_1_spec :
    Papers.arxiv_1902_09354.example4_1Matrix.IsCentrosym ∧
      (∀ i j, 0 ≤ Papers.arxiv_1902_09354.example4_1Matrix i j) ∧
      IsConstRowSum Papers.arxiv_1902_09354.example4_1Matrix 20 ∧
      (Papers.arxiv_1902_09354.example4_1Matrix.map Complex.ofReal).charpoly.roots =
        Papers.arxiv_1902_09354.example4_1Spectrum ∧
      Papers.arxiv_1902_09354.IsCentrosymNonnegSpectrum (n := 10)
        Papers.arxiv_1902_09354.example4_1Spectrum := by
  let C' := centrosymEvenBlock ex4_1A5 ex4_1B5
  let q : Fin 10 → ℝ := fun _ ↦ (1 / 5 : ℝ)
  have hEq := ex4_1_eq_centrosymEvenBlock_add
  have hC'cs : C'.IsCentrosym := isCentrosym_centrosymEvenBlock ex4_1A5 ex4_1B5
  have hOneSym : exchangeMatrix 10 ℝ *ᵥ (fun _ : Fin 10 ↦ (1 : ℝ)) = fun _ ↦ 1 := by
    ext i; simp
  have hqSym : exchangeMatrix 10 ℝ *ᵥ q = q := by
    ext i; rw [exchangeMatrix_mulVec]
  have hcs : Papers.arxiv_1902_09354.example4_1Matrix.IsCentrosym := by
    rw [hEq]
    exact hC'cs.add (isCentrosym_vecMulVec hOneSym hqSym)
  have hA5nn : ∀ i j, 0 ≤ ex4_1A5 i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [ex4_1A5]
  have hB5nn : ∀ i j, 0 ≤ ex4_1B5 i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [ex4_1B5]
  have hC'nn : ∀ i j, 0 ≤ C' i j :=
    (centrosymEvenBlock_nonneg_iff ex4_1A5 ex4_1B5).mpr ⟨hA5nn, hB5nn⟩
  have hnn : ∀ i j, 0 ≤ Papers.arxiv_1902_09354.example4_1Matrix i j := fun i j ↦ by
    rw [hEq]
    exact add_nonneg (hC'nn i j) (by simp [vecMulVec_apply])
  have hRow : IsConstRowSum Papers.arxiv_1902_09354.example4_1Matrix 20 := fun i ↦ by
    rw [sum_univ_ten]
    fin_cases i <;>
      simp only [Papers.arxiv_1902_09354.example4_1Matrix_def, Matrix.smul_apply, smul_eq_mul,
        Matrix.of_apply] <;> norm_num
  have hC'row : IsConstRowSum C' 18 := fun i ↦ by
    have hi := hRow i
    rw [hEq] at hi
    have hqsum : ∑ j : Fin 10, vecMulVec (fun _ : Fin 10 ↦ (1 : ℝ)) q i j = 2 := by
      simp [q, vecMulVec_apply]; norm_num
    simp only [Matrix.add_apply, Finset.sum_add_distrib] at hi
    rw [hqsum] at hi
    linarith
  let M₁ : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of ![
    ![3, 4, 5, 3, 3],
    ![4, 3, 5, 3, 3],
    ![5, 4, 3, 3, 3],
    ![7, 4, 5, 1, 1],
    ![3, 4, 5, 5, 1]
  ]
  let M₂ : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of ![
    ![-3, 0, 0, 0, 0],
    ![0, -3, -1, 0, 0],
    ![0, 1, -3, 0, 0],
    ![0, 0, 0, -1, -1],
    ![0, 0, 0, 1, -1]
  ]
  have hPlus : ex4_1A5 + exchangeMatrix 5 ℝ * ex4_1B5 = M₁ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ex4_1A5, ex4_1B5, M₁, exchangeMatrix_mul_apply] <;> norm_num
  have hMinus : ex4_1A5 - exchangeMatrix 5 ℝ * ex4_1B5 = M₂ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ex4_1A5, ex4_1B5, M₂, exchangeMatrix_mul_apply] <;> norm_num
  have hC'char : C'.charpoly = M₁.charpoly * M₂.charpoly := by
    rw [charpoly_centrosymEvenBlock, hPlus, hMinus]
  have hC'roots : (C'.map Complex.ofReal).charpoly.roots =
      (18 : ℂ) ::ₘ {(-1 : ℂ), -2, -3, -2 + 2 * Complex.I, -2 - 2 * Complex.I,
        -3 + Complex.I, -3 - Complex.I, -1 + Complex.I, -1 - Complex.I} := by
    rw [roots_map_ofReal_mul C' M₁ M₂ hC'char, ex4_1_M1_roots, ex4_1_M2_roots]
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
    abel
  have hv_ne : (fun _ : Fin 10 ↦ (1 : ℝ)) ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 0)
  have hbr := brauer_charpoly_roots_map_ofReal_eq_cons C' (fun _ ↦ 1) 18 q hv_ne
    hC'row.mulVec_one hC'roots
  have hdot : ((18 : ℝ) : ℂ) + ↑((fun _ : Fin 10 ↦ (1 : ℝ)) ⬝ᵥ q) = 20 := by
    rw [← Complex.ofReal_add]
    norm_cast
    rw [dotProduct, sum_univ_ten]
    norm_num [q]
  have hroots : (Papers.arxiv_1902_09354.example4_1Matrix.map Complex.ofReal).charpoly.roots =
      Papers.arxiv_1902_09354.example4_1Spectrum := by
    rw [hEq, hbr, hdot, Papers.arxiv_1902_09354.example4_1Spectrum_def]
    simp [Multiset.insert_eq_cons]
  exact ⟨hcs, hnn, hRow, hroots,
    (isCentrosymNonnegSpectrum_iff _).mpr ⟨_, hcs, hnn, hroots⟩⟩

end Example4_1

/-! ### 3. Concrete 8 × 8 Centrosymmetric Realization via Rado (Example 4.2) -/

section Example4_2

/-- Explicit `8 × 8` entrywise nonnegative centrosymmetric real matrix realizing
`Papers.arxiv_1902_09354.example4_2Spectrum`. -/
noncomputable def Papers.arxiv_1902_09354.example4_2Matrix : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of ![
    ![0, 0, 4, 1, 0, 0, 0, 3],
    ![2, 0, 2, 1, 0, 0, 0, 3],
    ![0, 4, 0, 1, 0, 0, 0, 3],
    ![11 / 2, 0, 0, 7 / 2, 5 / 2, 0, 0, 13 / 2],
    ![13 / 2, 0, 0, 5 / 2, 7 / 2, 0, 0, 11 / 2],
    ![3, 0, 0, 0, 1, 0, 4, 0],
    ![3, 0, 0, 0, 1, 2, 0, 2],
    ![3, 0, 0, 0, 1, 4, 0, 0]
  ]

/-- Definitional expansion of `Papers.arxiv_1902_09354.example4_2Matrix`. -/
theorem Papers.arxiv_1902_09354.example4_2Matrix_def :
    Papers.arxiv_1902_09354.example4_2Matrix =
      Matrix.of ![
        ![0, 0, 4, 1, 0, 0, 0, 3],
        ![2, 0, 2, 1, 0, 0, 0, 3],
        ![0, 4, 0, 1, 0, 0, 0, 3],
        ![11 / 2, 0, 0, 7 / 2, 5 / 2, 0, 0, 13 / 2],
        ![13 / 2, 0, 0, 5 / 2, 7 / 2, 0, 0, 11 / 2],
        ![3, 0, 0, 0, 1, 0, 4, 0],
        ![3, 0, 0, 0, 1, 2, 0, 2],
        ![3, 0, 0, 0, 1, 4, 0, 0]
      ] :=
  rfl

/-- Target `8`-element complex spectrum
`{10, 3, 1 + i, 1 - i, -2 + 2i, -2 - 2i, -2 + 2i, -2 - 2i}` realized by
`Papers.arxiv_1902_09354.example4_2Matrix`. -/
noncomputable def Papers.arxiv_1902_09354.example4_2Spectrum : Multiset ℂ :=
  {(10 : ℂ), 3, 1 + Complex.I, 1 - Complex.I,
    -2 + 2 * Complex.I, -2 - 2 * Complex.I, -2 + 2 * Complex.I, -2 - 2 * Complex.I}

/-- Definitional expansion of `Papers.arxiv_1902_09354.example4_2Spectrum`. -/
theorem Papers.arxiv_1902_09354.example4_2Spectrum_def :
    Papers.arxiv_1902_09354.example4_2Spectrum =
      {(10 : ℂ), 3, 1 + Complex.I, 1 - Complex.I,
        -2 + 2 * Complex.I, -2 - 2 * Complex.I, -2 + 2 * Complex.I, -2 - 2 * Complex.I} :=
  rfl

private lemma ex4_2_A1_roots :
    let A₁ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 0, 4], ![2, 0, 2], ![0, 4, 0]]
    (A₁.map Complex.ofReal).charpoly.roots =
      {(4 : ℂ), -2 + 2 * Complex.I, -2 - 2 * Complex.I} := by
  intro A₁
  have hchar : A₁.charpoly =
      (Polynomial.X - Polynomial.C 4) *
        (Polynomial.X ^ 2 + Polynomial.C 4 * Polynomial.X + Polynomial.C 8) := by
    rw [charpoly_fin_three_eq]
    simp [A₁, map_ofNat]
    ring
  have hI2 : (Polynomial.C Complex.I) ^ 2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  have hfac : (Polynomial.X ^ 2 + Polynomial.C (4 : ℂ) * Polynomial.X + Polynomial.C 8) =
      (Polynomial.X - Polynomial.C (-2 + 2 * Complex.I)) *
        (Polynomial.X - Polynomial.C (-2 - 2 * Complex.I)) := by
    have h4 : Polynomial.C (4 : ℂ) = 4 := map_ofNat _ 4
    have h8 : Polynomial.C (8 : ℂ) = 8 := map_ofNat _ 8
    have h2 : Polynomial.C (2 : ℂ) = 2 := map_ofNat _ 2
    rw [Polynomial.C_add, Polynomial.C_sub, Polynomial.C_neg, Polynomial.C_mul, h2, h4, h8]
    calc
      Polynomial.X ^ 2 + (4 : ℂ[X]) * Polynomial.X + 8
        = Polynomial.X ^ 2 + 4 * Polynomial.X + (4 - 4 * (-1 : ℂ[X])) := by ring
      _ = Polynomial.X ^ 2 + 4 * Polynomial.X + (4 - 4 * (Polynomial.C Complex.I) ^ 2) := by
          rw [hI2]
      _ = _ := by ring
  have hcharC : (A₁.map Complex.ofReal).charpoly =
      (Polynomial.X - Polynomial.C (4 : ℂ)) *
        ((Polynomial.X - Polynomial.C (-2 + 2 * Complex.I)) *
          (Polynomial.X - Polynomial.C (-2 - 2 * Complex.I))) := by
    rw [charpoly_map_ofReal, hchar]
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, Complex.ofRealHom_eq_coe, Complex.ofReal_ofNat]
    rw [hfac]
  rw [hcharC, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _))),
    Polynomial.roots_mul
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]

private lemma ex4_2_B_roots :
    let B : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of ![
      ![4, 1, 0, 3],
      ![11 / 2, 7 / 2, 5 / 2, 13 / 2],
      ![13 / 2, 5 / 2, 7 / 2, 11 / 2],
      ![3, 0, 1, 4]
    ]
    (B.map Complex.ofReal).charpoly.roots =
      {(10 : ℂ), 3, 1 + Complex.I, 1 - Complex.I} := by
  intro B
  let B_A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![4, 1], ![11 / 2, 7 / 2]]
  let B_B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![13 / 2, 5 / 2], ![3, 0]]
  have hB_blk : B = centrosymEvenBlock B_A B_B := by
    have hinl : ∀ k : Fin 2, centrosymEvenEquiv 2 (Sum.inl k) = ⟨k.1, by omega⟩ :=
      fun _ ↦ Fin.ext rfl
    have hinr : ∀ k : Fin 2, centrosymEvenEquiv 2 (Sum.inr k) = ⟨2 + k.1, by omega⟩ :=
      fun _ ↦ Fin.ext rfl
    ext u v
    obtain ⟨u, rfl⟩ := (centrosymEvenEquiv 2).surjective u
    obtain ⟨v, rfl⟩ := (centrosymEvenEquiv 2).surjective v
    rcases u with i | i <;> rcases v with j | j
    · rw [centrosymEvenBlock_apply_inl_inl, hinl, hinl]
      fin_cases i <;> fin_cases j <;> simp [B, B_A]
    · rw [centrosymEvenBlock_apply_inl_inr, hinl, hinr]
      fin_cases i <;> fin_cases j <;> simp [B, B_B]
    · rw [centrosymEvenBlock_apply_inr_inl, hinr, hinl]
      fin_cases i <;> fin_cases j <;> simp [B, B_B]
    · rw [centrosymEvenBlock_apply_inr_inr, hinr, hinr]
      fin_cases i <;> fin_cases j <;> simp [B, B_A]
  let M₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![7, 1], ![12, 6]]
  let M₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![-1, 1]]
  have hPlus : B_A + exchangeMatrix 2 ℝ * B_B = M₁ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B_A, B_B, M₁, exchangeMatrix_mul_apply] <;> norm_num
  have hMinus : B_A - exchangeMatrix 2 ℝ * B_B = M₂ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B_A, B_B, M₂, exchangeMatrix_mul_apply] <;> norm_num
  have hBchar : B.charpoly = M₁.charpoly * M₂.charpoly := by
    rw [hB_blk, charpoly_centrosymEvenBlock, hPlus, hMinus]
  have hR1 : (M₁.map Complex.ofReal).charpoly.roots = {(10 : ℂ), 3} := by
    refine roots_fin_two_of_eq ?_
    have h13 : ((7 + 6 : ℝ) : ℂ) = 13 := by norm_num
    have h30 : ((7 * 6 - 1 * 12 : ℝ) : ℂ) = 30 := by norm_num
    rw [h13, h30]
    simp only [map_ofNat]
    ring
  have hR2 : (M₂.map Complex.ofReal).charpoly.roots = {1 + Complex.I, 1 - Complex.I} := by
    refine roots_fin_two_of_eq ?_
    have h2 : ((1 + 1 : ℝ) : ℂ) = 2 := by norm_num
    have hdet : ((1 * 1 - 1 * -1 : ℝ) : ℂ) = 2 := by norm_num
    have hI2 : (Polynomial.C Complex.I) ^ 2 = -1 := by
      rw [← map_pow, Complex.I_sq, map_neg, map_one]
    rw [h2, hdet, map_ofNat, Polynomial.C_add, Polynomial.C_sub, Polynomial.C_1]
    calc
      Polynomial.X ^ 2 - (2 : ℂ[X]) * Polynomial.X + 2
        = Polynomial.X ^ 2 - 2 * Polynomial.X + (1 - (-1 : ℂ[X])) := by ring
      _ = Polynomial.X ^ 2 - 2 * Polynomial.X + (1 - (Polynomial.C Complex.I) ^ 2) := by
          rw [hI2]
      _ = _ := by ring
  rw [roots_map_ofReal_mul B M₁ M₂ hBchar, hR1, hR2]
  simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
  abel

private noncomputable def ex4_2AblkMat : Matrix (Fin 8) (Fin 8) ℝ := Matrix.of ![
  ![0, 0, 4, 0, 0, 0, 0, 0],
  ![2, 0, 2, 0, 0, 0, 0, 0],
  ![0, 4, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 7 / 2, 0, 0, 0, 0],
  ![0, 0, 0, 0, 7 / 2, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 4, 0],
  ![0, 0, 0, 0, 0, 2, 0, 2],
  ![0, 0, 0, 0, 0, 4, 0, 0]
]

private noncomputable def ex4_2X : Matrix (Fin 8) (Fin 4) ℝ := Matrix.of ![
  ![1, 0, 0, 0],
  ![1, 0, 0, 0],
  ![1, 0, 0, 0],
  ![0, 1, 0, 0],
  ![0, 0, 1, 0],
  ![0, 0, 0, 1],
  ![0, 0, 0, 1],
  ![0, 0, 0, 1]
]

private noncomputable def ex4_2Cpert : Matrix (Fin 4) (Fin 8) ℝ := Matrix.of ![
  ![0, 0, 0, 1, 0, 0, 0, 3],
  ![11 / 2, 0, 0, 0, 5 / 2, 0, 0, 13 / 2],
  ![13 / 2, 0, 0, 5 / 2, 0, 0, 0, 11 / 2],
  ![3, 0, 0, 0, 1, 0, 0, 0]
]

private lemma ex4_2_eq_add_mul :
    Papers.arxiv_1902_09354.example4_2Matrix = ex4_2AblkMat + ex4_2X * ex4_2Cpert := by
  ext i j
  rw [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp only [Papers.arxiv_1902_09354.example4_2Matrix_def, ex4_2AblkMat, ex4_2X, ex4_2Cpert,
      Matrix.of_apply, Matrix.cons_val_zero] <;>
    norm_num

private lemma ex4_2_Ablk_roots :
    let Ω : Matrix (Fin 4) (Fin 4) ℝ := diagonal ![4, 7 / 2, 7 / 2, 4]
    (ex4_2AblkMat.map Complex.ofReal).charpoly.roots =
      (Ω.map Complex.ofReal).charpoly.roots +
        {-2 + 2 * Complex.I, -2 - 2 * Complex.I, -2 + 2 * Complex.I, -2 - 2 * Complex.I} := by
  intro Ω
  let A₁ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 0, 4], ![2, 0, 2], ![0, 4, 0]]
  let A₁rev : Matrix (Fin 3) (Fin 3) ℝ := A₁.submatrix Fin.rev Fin.rev
  let eL : Fin 3 ⊕ Fin 1 ≃ Fin 4 := finSumFinEquiv
  let eR : Fin 1 ⊕ Fin 3 ≃ Fin 4 := finSumFinEquiv
  let e₈ : Fin 4 ⊕ Fin 4 ≃ Fin 8 := finSumFinEquiv
  let BL : Matrix (Fin 4) (Fin 4) ℝ :=
    (fromBlocks A₁ 0 0 (Matrix.of fun _ _ : Fin 1 ↦ (7 / 2 : ℝ))).reindex eL eL
  let BR : Matrix (Fin 4) (Fin 4) ℝ :=
    (fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ (7 / 2 : ℝ)) 0 0 A₁rev).reindex eR eR
  have hBL_eq : BL = Matrix.of ![
      ![0, 0, 4, 0],
      ![2, 0, 2, 0],
      ![0, 4, 0, 0],
      ![0, 0, 0, 7 / 2]
    ] := by
    have hL_inl : ∀ k : Fin 3, eL (Sum.inl k) = ⟨k.1, by omega⟩ := fun _ ↦ Fin.ext rfl
    have hL_inr : ∀ k : Fin 1, eL (Sum.inr k) = ⟨3 + k.1, by omega⟩ := fun _ ↦ Fin.ext rfl
    ext u v
    obtain ⟨u, rfl⟩ := eL.surjective u
    obtain ⟨v, rfl⟩ := eL.surjective v
    dsimp only [BL]
    rcases u with i | a <;> rcases v with j | b
    · rw [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        fromBlocks_apply₁₁, hL_inl, hL_inl]
      fin_cases i <;> fin_cases j <;> simp [A₁]
    · rw [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        fromBlocks_apply₁₂, Matrix.zero_apply, hL_inl, hL_inr]
      fin_cases i <;> fin_cases b <;> rfl
    · rw [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        fromBlocks_apply₂₁, Matrix.zero_apply, hL_inr, hL_inl]
      fin_cases a; fin_cases j <;> rfl
    · rw [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        fromBlocks_apply₂₂, hL_inr, hL_inr]
      fin_cases a; fin_cases b; rfl
  have hBR_eq : BR = Matrix.of ![
      ![7 / 2, 0, 0, 0],
      ![0, 0, 4, 0],
      ![0, 2, 0, 2],
      ![0, 4, 0, 0]
    ] := by
    have hR_inl : ∀ k : Fin 1, eR (Sum.inl k) = ⟨k.1, by omega⟩ := fun _ ↦ Fin.ext rfl
    have hR_inr : ∀ k : Fin 3, eR (Sum.inr k) = ⟨1 + k.1, by omega⟩ := fun _ ↦ Fin.ext rfl
    ext u v
    obtain ⟨u, rfl⟩ := eR.surjective u
    obtain ⟨v, rfl⟩ := eR.surjective v
    dsimp only [BR]
    rcases u with a | i <;> rcases v with b | j
    · rw [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        fromBlocks_apply₁₁, hR_inl, hR_inl]
      fin_cases a; fin_cases b; rfl
    · rw [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        fromBlocks_apply₁₂, Matrix.zero_apply, hR_inl, hR_inr]
      fin_cases a; fin_cases j <;> rfl
    · rw [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        fromBlocks_apply₂₁, Matrix.zero_apply, hR_inr, hR_inl]
      fin_cases i <;> fin_cases b <;> rfl
    · rw [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        fromBlocks_apply₂₂, hR_inr, hR_inr]
      fin_cases i <;> fin_cases j <;> simp [A₁rev, A₁]
  have hAblk_eq : ex4_2AblkMat = (fromBlocks BL 0 0 BR).reindex e₈ e₈ := by
    have h8_inl : ∀ k : Fin 4, e₈ (Sum.inl k) = ⟨k.1, by omega⟩ := fun _ ↦ Fin.ext rfl
    have h8_inr : ∀ k : Fin 4, e₈ (Sum.inr k) = ⟨4 + k.1, by omega⟩ := fun _ ↦ Fin.ext rfl
    ext u v
    obtain ⟨u, rfl⟩ := e₈.surjective u
    obtain ⟨v, rfl⟩ := e₈.surjective v
    rcases u with i | i <;> rcases v with j | j
    · rw [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        fromBlocks_apply₁₁, hBL_eq, h8_inl, h8_inl]
      fin_cases i <;> fin_cases j <;> simp [ex4_2AblkMat]
    · rw [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        fromBlocks_apply₁₂, Matrix.zero_apply, h8_inl, h8_inr]
      fin_cases i <;> fin_cases j <;> rfl
    · rw [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        fromBlocks_apply₂₁, Matrix.zero_apply, h8_inr, h8_inl]
      fin_cases i <;> fin_cases j <;> rfl
    · rw [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        fromBlocks_apply₂₂, hBR_eq, h8_inr, h8_inr]
      fin_cases i <;> fin_cases j <;> simp [ex4_2AblkMat]
  have hA₁rev_roots : (A₁rev.map Complex.ofReal).charpoly.roots =
      {(4 : ℂ), -2 + 2 * Complex.I, -2 - 2 * Complex.I} := by
    have hre : A₁rev = A₁.reindex Fin.revPerm Fin.revPerm := by ext i j; rfl
    have hmap :
        A₁rev.map Complex.ofReal = (A₁.map Complex.ofReal).reindex Fin.revPerm Fin.revPerm := by
      rw [hre]; ext i j; simp
    rw [hmap, charpoly_reindex, ex4_2_A1_roots]
  have hBL : (BL.map Complex.ofReal).charpoly.roots =
      {(4 : ℂ), 7 / 2, -2 + 2 * Complex.I, -2 - 2 * Complex.I} := by
    rw [roots_of_fromBlocks_zero₁₂_reindex BL eL _ _ 0 rfl, ex4_2_A1_roots,
      roots_fin_one_map_ofReal (7 / 2)]
    simp only [Complex.ofReal_div, Complex.ofReal_ofNat, Multiset.insert_eq_cons,
      ← Multiset.singleton_add]
    abel
  have hBR : (BR.map Complex.ofReal).charpoly.roots =
      {(7 / 2 : ℂ), 4, -2 + 2 * Complex.I, -2 - 2 * Complex.I} := by
    rw [roots_of_fromBlocks_zero₁₂_reindex BR eR _ _ 0 rfl,
      roots_fin_one_map_ofReal (7 / 2), hA₁rev_roots]
    simp only [Complex.ofReal_div, Complex.ofReal_ofNat, Multiset.insert_eq_cons,
      ← Multiset.singleton_add]
  have hΩroots : (Ω.map Complex.ofReal).charpoly.roots = {(4 : ℂ), 7 / 2, 7 / 2, 4} := by
    have hmap :
        Ω.map Complex.ofReal = diagonal (fun i : Fin 4 ↦ (![4, 7 / 2, 7 / 2, 4] i : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij; fin_cases i <;> simp [Ω]
      · simp [Ω, hij]
    rw [hmap, charpoly_diagonal]
    have hprod : (∏ i : Fin 4, (Polynomial.X - Polynomial.C (![(4 : ℂ), 7 / 2, 7 / 2, 4] i))) =
        (Polynomial.X - Polynomial.C 4) * (Polynomial.X - Polynomial.C (7 / 2)) *
          (Polynomial.X - Polynomial.C (7 / 2)) * (Polynomial.X - Polynomial.C 4) := by
      rw [Fin.prod_univ_four]; simp
    have hp : (∏ i : Fin 4, (Polynomial.X - Polynomial.C (![(4 : ℂ), 7 / 2, 7 / 2, 4] i))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero _
    rw [hprod] at hp ⊢
    rw [Polynomial.roots_mul hp,
      Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
        (Polynomial.X_sub_C_ne_zero _)) (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
        (Polynomial.X_sub_C_ne_zero _))]
    simp only [Polynomial.roots_X_sub_C, Multiset.insert_eq_cons, ← Multiset.singleton_add]
    abel
  rw [roots_of_fromBlocks_zero₁₂_reindex ex4_2AblkMat e₈ _ _ 0 hAblk_eq, hBL, hBR, hΩroots]
  simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
  abel

/-- Complete verification of the `8 × 8` example:
`Papers.arxiv_1902_09354.example4_2Matrix` is centrosymmetric, entrywise nonnegative, and has
complex eigenvalue multiset `Papers.arxiv_1902_09354.example4_2Spectrum`. -/
theorem Papers.arxiv_1902_09354.example4_2_spec :
    Papers.arxiv_1902_09354.example4_2Matrix.IsCentrosym ∧
      (∀ i j, 0 ≤ Papers.arxiv_1902_09354.example4_2Matrix i j) ∧
      (Papers.arxiv_1902_09354.example4_2Matrix.map Complex.ofReal).charpoly.roots =
        Papers.arxiv_1902_09354.example4_2Spectrum ∧
      Papers.arxiv_1902_09354.IsCentrosymNonnegSpectrum (n := 8)
        Papers.arxiv_1902_09354.example4_2Spectrum := by
  let A₄ : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of ![
    ![0, 0, 4, 1],
    ![2, 0, 2, 1],
    ![0, 4, 0, 1],
    ![11 / 2, 0, 0, 7 / 2]
  ]
  let B₄ : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of ![
    ![13 / 2, 0, 0, 5 / 2],
    ![3, 0, 0, 0],
    ![3, 0, 0, 0],
    ![3, 0, 0, 0]
  ]
  have hBlkEq : Papers.arxiv_1902_09354.example4_2Matrix = centrosymEvenBlock A₄ B₄ := by
    have hinl : ∀ k : Fin 4, centrosymEvenEquiv 4 (Sum.inl k) = ⟨k.1, by omega⟩ :=
      fun _ ↦ Fin.ext rfl
    have hinr : ∀ k : Fin 4, centrosymEvenEquiv 4 (Sum.inr k) = ⟨4 + k.1, by omega⟩ :=
      fun _ ↦ Fin.ext rfl
    ext u v
    obtain ⟨u, rfl⟩ := (centrosymEvenEquiv 4).surjective u
    obtain ⟨v, rfl⟩ := (centrosymEvenEquiv 4).surjective v
    rcases u with i | i <;> rcases v with j | j
    · rw [centrosymEvenBlock_apply_inl_inl, hinl, hinl]
      fin_cases i <;> fin_cases j <;>
        simp [Papers.arxiv_1902_09354.example4_2Matrix_def, A₄]
    · rw [centrosymEvenBlock_apply_inl_inr, hinl, hinr]
      fin_cases i <;> fin_cases j <;>
        simp [Papers.arxiv_1902_09354.example4_2Matrix_def, B₄]
    · rw [centrosymEvenBlock_apply_inr_inl, hinr, hinl]
      fin_cases i <;> fin_cases j <;>
        simp [Papers.arxiv_1902_09354.example4_2Matrix_def, B₄]
    · rw [centrosymEvenBlock_apply_inr_inr, hinr, hinr]
      fin_cases i <;> fin_cases j <;>
        simp [Papers.arxiv_1902_09354.example4_2Matrix_def, A₄]
  have hcs : Papers.arxiv_1902_09354.example4_2Matrix.IsCentrosym := by
    rw [hBlkEq]
    exact isCentrosym_centrosymEvenBlock A₄ B₄
  have hA4nn : ∀ i j, 0 ≤ A₄ i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [A₄] <;> norm_num
  have hB4nn : ∀ i j, 0 ≤ B₄ i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [B₄] <;> norm_num
  have hnn : ∀ i j, 0 ≤ Papers.arxiv_1902_09354.example4_2Matrix i j := by
    rw [hBlkEq]
    exact (centrosymEvenBlock_nonneg_iff A₄ B₄).mpr ⟨hA4nn, hB4nn⟩
  let Ω : Matrix (Fin 4) (Fin 4) ℝ := diagonal ![4, 7 / 2, 7 / 2, 4]
  let B : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of ![
    ![4, 1, 0, 3],
    ![11 / 2, 7 / 2, 5 / 2, 13 / 2],
    ![13 / 2, 5 / 2, 7 / 2, 11 / 2],
    ![3, 0, 1, 4]
  ]
  have hXinj : Function.Injective ex4_2X.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    ext k
    fin_cases k
    · simpa [ex4_2X, mulVecLin_apply, mulVec, dotProduct, Fin.sum_univ_four] using congrFun hv 0
    · simpa [ex4_2X, mulVecLin_apply, mulVec, dotProduct, Fin.sum_univ_four] using congrFun hv 3
    · simpa [ex4_2X, mulVecLin_apply, mulVec, dotProduct, Fin.sum_univ_four] using congrFun hv 4
    · simpa [ex4_2X, mulVecLin_apply, mulVec, dotProduct, Fin.sum_univ_four] using congrFun hv 5
  have hMX : ex4_2AblkMat * ex4_2X = ex4_2X * Ω := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_eight, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;>
      simp only [ex4_2AblkMat, ex4_2X, Ω, Matrix.of_apply, Matrix.diagonal_apply,
        Matrix.cons_val_zero] <;>
      norm_num
  have hB_eq : Ω + ex4_2Cpert * ex4_2X = B := by
    ext i j
    rw [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_eight]
    fin_cases i <;> fin_cases j <;>
      simp only [Ω, ex4_2Cpert, ex4_2X, B, Matrix.of_apply, Matrix.diagonal_apply,
        Matrix.cons_val_zero] <;>
      norm_num
  let S_keep : Multiset ℂ :=
    {-2 + 2 * Complex.I, -2 - 2 * Complex.I, -2 + 2 * Complex.I, -2 - 2 * Complex.I}
  have hRado := Matrix.rado_charpoly_roots_map_ofReal_of_eq_add ex4_2AblkMat ex4_2X Ω ex4_2Cpert
    hXinj hMX ex4_2_Ablk_roots
  have hroots : (Papers.arxiv_1902_09354.example4_2Matrix.map Complex.ofReal).charpoly.roots =
      Papers.arxiv_1902_09354.example4_2Spectrum := by
    rw [ex4_2_eq_add_mul, hRado, hB_eq, ex4_2_B_roots,
      Papers.arxiv_1902_09354.example4_2Spectrum_def]
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
    abel
  exact ⟨hcs, hnn, hroots, (isCentrosymNonnegSpectrum_iff _).mpr ⟨_, hcs, hnn, hroots⟩⟩

/-- Direct instantiation of the even-order centrosymmetric Rado perturbation theorem and the
order-four complex prescribed-diagonal theorem on `Papers.arxiv_1902_09354.example4_2Spectrum`:
partitioning into `Λ₀ = {10, 3, 1 + i, 1 - i}`, `Λ_sub 0 = {-2 + 2i, -2 - 2i}`, and `Λ_sub 1 = 0`
with `ω = ![4, 7 / 2]` satisfies every hypothesis jointly and realizes `example4_2Spectrum` in
dimension `8`. -/
theorem Papers.arxiv_1902_09354.example4_2_via_even_partition :
    Papers.arxiv_1902_09354.IsCentrosymNonnegSpectrum (n := 8)
      Papers.arxiv_1902_09354.example4_2Spectrum := by
  let p : Fin 2 → ℕ
    | 0 => 2
    | 1 => 0
  let ω : Fin 2 → ℝ
    | 0 => 4
    | 1 => 7 / 2
  let Λ₀ : Multiset ℂ := {(10 : ℂ), 3, 1 + Complex.I, 1 - Complex.I}
  let Λ_sub : Fin 2 → Multiset ℂ
    | 0 => {-2 + 2 * Complex.I, -2 - 2 * Complex.I}
    | 1 => 0
  have hn : (8 : ℕ) = 2 * 2 + 2 * ∑ k : Fin 2, p k := by simp [p, Fin.sum_univ_two]
  have hpart :
      Papers.arxiv_1902_09354.example4_2Spectrum = Λ₀ + 2 • ∑ k : Fin 2, Λ_sub k := by
    rw [Papers.arxiv_1902_09354.example4_2Spectrum_def, Fin.sum_univ_two]
    simp only [Λ₀, Λ_sub, add_zero, two_nsmul, Multiset.insert_eq_cons, ← Multiset.singleton_add]
    abel
  have hω_nonneg : ∀ k : Fin 2, 0 ≤ ω k := fun k ↦ by fin_cases k <;> norm_num [ω]
  have hΓ : ∀ k : Fin 2, IsNonnegSpectrum (n := p k + 1) ((ω k : ℂ) ::ₘ Λ_sub k) := fun k ↦ by
    rcases (show k = 0 ∨ k = 1 by fin_cases k <;> simp) with rfl | rfl
    · change IsNonnegSpectrum (n := 3) ((4 : ℂ) ::ₘ {-2 + 2 * Complex.I, -2 - 2 * Complex.I})
      refine ⟨Matrix.of ![![0, 0, 4], ![2, 0, 2], ![0, 4, 0]], fun i j ↦ ?_, ?_⟩
      · fin_cases i <;> fin_cases j <;> simp [Matrix.of_apply]
      · simpa [Multiset.insert_eq_cons] using ex4_2_A1_roots
    · change IsNonnegSpectrum (n := 1) (((7 / 2 : ℝ) : ℂ) ::ₘ 0)
      refine ⟨Matrix.of fun _ _ : Fin 1 ↦ (7 / 2 : ℝ), fun _ _ ↦ by simp; norm_num, ?_⟩
      exact roots_fin_one_map_ofReal (7 / 2)
  have hω_perron : ∀ k : Fin 2, ∀ z ∈ Λ_sub k, ‖z‖ ≤ ω k := fun k z hz ↦ by
    rcases (show k = 0 ∨ k = 1 by fin_cases k <;> simp) with rfl | rfl
    · change z ∈ ({-2 + 2 * Complex.I, -2 - 2 * Complex.I} : Multiset ℂ) at hz
      rw [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
      have hsq : ∀ w : ℂ, ‖w‖ ^ 2 ≤ (4 : ℝ) ^ 2 → ‖w‖ ≤ 4 := fun w hw ↦ by
        nlinarith [norm_nonneg w]
      rcases hz with rfl | rfl
      · refine hsq _ ?_
        rw [Complex.sq_norm, Complex.normSq_apply]
        norm_num
      · refine hsq _ ?_
        rw [Complex.sq_norm, Complex.normSq_apply]
        norm_num
    · change z ∈ (0 : Multiset ℂ) at hz
      simp at hz
  have hB : ∃ B : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ,
      B.IsCentrosym ∧ (∀ i j, 0 ≤ B i j) ∧ (B.map Complex.ofReal).charpoly.roots = Λ₀ ∧
        ∀ i, B i i = Papers.arxiv_1902_09354.centrosymEvenDiag ω i := by
    obtain ⟨B, hBcs, hBnn, hBroots, hBdiag⟩ :=
      Papers.arxiv_1902_09354.exists_centrosymNonneg_fin_four_complex_diag
        (lam₁ := 10) (lam₂ := 3) (a := 1) (b := 1) (ω₁ := 4) (ω₂ := 7 / 2)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine ⟨B, hBcs, hBnn, by simpa [Λ₀] using hBroots, fun i ↦ ?_⟩
    rw [hBdiag i]
    fin_cases i
    · change (4 : ℝ) =
        Papers.arxiv_1902_09354.centrosymEvenDiag ω (centrosymEvenEquiv 2 (Sum.inl 0))
      rw [centrosymEvenDiag_apply_inl]
    · change (7 / 2 : ℝ) =
        Papers.arxiv_1902_09354.centrosymEvenDiag ω (centrosymEvenEquiv 2 (Sum.inl 1))
      rw [centrosymEvenDiag_apply_inl]
    · change (7 / 2 : ℝ) =
        Papers.arxiv_1902_09354.centrosymEvenDiag ω (centrosymEvenEquiv 2 (Sum.inr 0))
      rw [centrosymEvenDiag_apply_inr]; rfl
    · change (4 : ℝ) =
        Papers.arxiv_1902_09354.centrosymEvenDiag ω (centrosymEvenEquiv 2 (Sum.inr 1))
      rw [centrosymEvenDiag_apply_inr]; rfl
  exact Papers.arxiv_1902_09354.isCentrosymNonnegSpectrum_of_even_partition
    hn hpart hω_nonneg hΓ hω_perron hB

end Example4_2

/-! ### 4. SJC Diagonal-Nonnegativity Erratum Counterexample -/

section SJCCounterexample

/-- Sharpness counterexample showing that the diagonal nonnegativity condition `∀ i, 0 ≤ ω i` is
necessary in the Soto–Julio–Collao (SJC) prescribed-diagonal realization equivalence: for
`S = {-1, -1}`, `lam₁ = 3`, and `ω = ![2, 0, -1]`, the SJC spectral domination and trace-sum
hypotheses hold, yet no `3 × 3` entrywise nonnegative matrix can have diagonal `ω` and spectrum
`{3, -1, -1}`. -/
theorem Papers.arxiv_1902_09354.sjc_omega_nonneg_counterexample :
    let S : Multiset ℂ := {(-1 : ℂ), -1}
    let ω : Fin 3 → ℝ := ![2, 0, -1]
    IsNonnegSpectrum (n := 3) ((-S.sum.re : ℂ) ::ₘ S) ∧
      (∀ z ∈ S, ‖z‖ ≤ -S.sum.re) ∧ -S.sum.re ≤ (3 : ℝ) ∧
      ∑ i, ω i = (3 : ℝ) + S.sum.re ∧ (∃ i, ω i < 0) ∧
      ¬ ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
        (∀ i j, 0 ≤ A i j) ∧ (∀ i, A i i = ω i) ∧
          (A.map Complex.ofReal).charpoly.roots = (3 : ℂ) ::ₘ S :=
  Matrix.sjc_sharpness_omega_nonneg_counterexample

end SJCCounterexample

/-! ### 5. Non-Degenerate Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Non-vacuity witness for strictly positive centrosymmetric realization in order `4`:
`{5, 3, 2, 1}` satisfies all hypotheses of the strict positive realization theorem and belongs to
`IsCentrosymPosSpectrum (n := 4)`. -/
theorem Papers.arxiv_1902_09354.thm3_2_fin_four_pos_witness :
    Papers.arxiv_1902_09354.IsCentrosymPosSpectrum (n := 4) {(5 : ℂ), 3, 2, 1} := by
  let lam : Fin 4 → ℝ := ![5, 3, 2, 1]
  have hanti : Antitone lam := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num [lam]
  have hstrict : lam 1 < lam 0 := by norm_num [lam]
  have hnn : ∀ i, 0 ≤ lam i := fun i ↦ by fin_cases i <;> norm_num [lam]
  have hres := Papers.arxiv_1902_09354.isCentrosymPosSpectrum_of_real_nonneg_strict
    (n := 4) (by decide) lam hanti hstrict hnn
  have hmap : (Finset.univ.val.map fun i : Fin 4 ↦ (lam i : ℂ)) = {(5 : ℂ), 3, 2, 1} := by
    rw [show (Finset.univ : Finset (Fin 4)).val = {(0 : Fin 4), 1, 2, 3} from by decide]
    simp [lam, Multiset.insert_eq_cons]
  rwa [hmap] at hres

/-- Non-vacuity witness for the odd-order centrosymmetric Rado perturbation theorem in order `7`
(`m = 1`, `p = ![1]`, `p_mid = 2`): jointly instantiating `centrosymFinThreeWitness` (`{11, 1, 1}`,
diagonal `![2, 9, 2]`), `{2, -1}`, and the `3 × 3` centrosymmetric nonnegative matrix
`[[4, 0, 5], [0, 2, 0], [5, 0, 4]]` (`{9, 2, -1}`) yields
`IsCentrosymNonnegSpectrum (n := 7) {11, 2, 1, 1, -1, -1, -1}`. -/
theorem Papers.arxiv_1902_09354.thm3_5_odd_partition_fin_seven_witness :
    Papers.arxiv_1902_09354.IsCentrosymNonnegSpectrum (n := 7)
      {(11 : ℂ), 2, 1, 1, -1, -1, -1} := by
  let p : Fin 1 → ℕ := ![1]
  let ω : Fin 1 → ℝ := ![2]
  let ω_mid : ℝ := 9
  let Λ₀ : Multiset ℂ := {(11 : ℂ), 1, 1}
  let Λ_sub : Fin 1 → Multiset ℂ := ![{(-1 : ℂ)}]
  let Λ_mid : Multiset ℂ := {(2 : ℂ), -1}
  let Λ : Multiset ℂ := {(11 : ℂ), 2, 1, 1, -1, -1, -1}
  have hn : (7 : ℕ) = (2 * 1 + 1) + 2 * (∑ k : Fin 1, p k) + 2 := by
    simp [p]
  have hpart : Λ = Λ₀ + (2 • ∑ k : Fin 1, Λ_sub k) + Λ_mid := by
    simp only [Λ, Λ₀, Λ_sub, Λ_mid, Fin.sum_univ_one, Matrix.cons_val_zero, two_nsmul,
      Multiset.insert_eq_cons, ← Multiset.singleton_add]
    abel
  have hω_nonneg : ∀ k : Fin 1, 0 ≤ ω k := fun k ↦ by fin_cases k; norm_num [ω]
  have hω_mid_nonneg : (0 : ℝ) ≤ ω_mid := by norm_num [ω_mid]
  have hΓ : ∀ k : Fin 1, IsNonnegSpectrum (n := p k + 1) ((ω k : ℂ) ::ₘ Λ_sub k) := by
    intro k
    rcases Fin.eq_zero k with rfl
    dsimp only [p, ω, Λ_sub]
    refine ⟨Matrix.of ![![1, 2], ![1, 0]], fun i j ↦ ?_, ?_⟩
    · fin_cases i <;> fin_cases j
      · norm_num
      · change (0 : ℝ) ≤ ![1, 2] 1; norm_num
      · change (0 : ℝ) ≤ ![![1, 2], ![1, 0]] 1 0; norm_num
      · change (0 : ℝ) ≤ ![![1, 2], ![1, 0]] 1 1; norm_num
    · have hroots : ((Matrix.of ![![(1 : ℝ), 2], ![1, 0]]).map Complex.ofReal).charpoly.roots =
          {(2 : ℂ), -1} := by
        refine roots_fin_two_of_eq ?_
        have h1 : ((1 + 0 : ℝ) : ℂ) = 1 := by norm_num
        have hm2 : ((1 * 0 - 2 * 1 : ℝ) : ℂ) = -2 := by norm_num
        rw [h1, hm2]
        simp only [Polynomial.C_neg, Polynomial.C_1, map_ofNat]
        ring
      have hωeq : ((![2] 0 : ℝ) : ℂ) ::ₘ ![{(-1 : ℂ)}] 0 = {(2 : ℂ), -1} := by
        simp [Multiset.insert_eq_cons]
      rw [hωeq]
      exact hroots
  have hΓ_mid : Papers.arxiv_1902_09354.IsCentrosymNonnegSpectrum (n := 2 + 1)
      ((ω_mid : ℂ) ::ₘ Λ_mid) := by
    let A_mid := centrosymOddBlock (Matrix.of fun _ _ : Fin 1 ↦ (4 : ℝ))
      (Matrix.of fun _ _ : Fin 1 ↦ (5 : ℝ)) 0 0 2
    refine (isCentrosymNonnegSpectrum_iff _).mpr
      ⟨A_mid, isCentrosym_centrosymOddBlock _ _ _ _ _, ?_, ?_⟩
    · exact (centrosymOddBlock_nonneg_iff (m := 1) _ _ _ _ _).mpr
        ⟨fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num, fun _ ↦ le_rfl,
          fun _ ↦ le_rfl, by norm_num⟩
    · let M_b := centrosymOddBorderLeft (Matrix.of fun _ _ : Fin 1 ↦ (4 : ℝ))
        (Matrix.of fun _ _ : Fin 1 ↦ (5 : ℝ)) 0 0 2
      let D_m : Matrix (Fin 1) (Fin 1) ℝ :=
        Matrix.of (fun _ _ : Fin 1 ↦ (4 : ℝ)) -
          exchangeMatrix 1 ℝ * Matrix.of (fun _ _ : Fin 1 ↦ (5 : ℝ))
      have hM_b_eq : M_b = Matrix.of ![![2, 0], ![0, 9]] := by
        ext u v
        obtain ⟨u, rfl⟩ := (finOneSumFinEquiv 1).surjective u
        obtain ⟨v, rfl⟩ := (finOneSumFinEquiv 1).surjective v
        dsimp only [M_b]
        rcases u with l | i <;> rcases v with l' | j
        · rcases Subsingleton.elim l 0 with rfl; rcases Subsingleton.elim l' 0 with rfl
          rw [centrosymOddBorderLeft_apply_inl_inl]; rfl
        · rcases Subsingleton.elim l 0 with rfl; rcases Subsingleton.elim j 0 with rfl
          rw [centrosymOddBorderLeft_apply_inl_inr]; simp; rfl
        · rcases Subsingleton.elim i 0 with rfl; rcases Subsingleton.elim l' 0 with rfl
          rw [centrosymOddBorderLeft_apply_inr_inl]; simp; rfl
        · rcases Subsingleton.elim i 0 with rfl; rcases Subsingleton.elim j 0 with rfl
          rw [centrosymOddBorderLeft_apply_inr_inr]
          simp only [Matrix.add_apply, Matrix.of_apply, exchangeMatrix_mul_apply]
          norm_num
          rfl
      have hM_b_roots : (M_b.map Complex.ofReal).charpoly.roots = {(2 : ℂ), 9} := by
        rw [hM_b_eq]
        refine roots_fin_two_of_eq ?_
        have h11 : ((2 + 9 : ℝ) : ℂ) = 11 := by norm_num
        have h18 : ((2 * 9 - 0 * 0 : ℝ) : ℂ) = 18 := by norm_num
        rw [h11, h18]
        simp only [map_ofNat]
        ring
      have hD_m_eq : D_m = Matrix.of fun _ _ : Fin 1 ↦ (-1 : ℝ) := by
        ext i j; fin_cases i; fin_cases j
        simp [D_m, exchangeMatrix_mul_apply]
        norm_num
      have hchar : A_mid.charpoly = M_b.charpoly * D_m.charpoly :=
        charpoly_centrosymOddBlock_left _ _ _ _ _
      rw [roots_map_ofReal_mul A_mid M_b D_m hchar, hM_b_roots, hD_m_eq,
        roots_fin_one_map_ofReal (-1)]
      simp only [ω_mid, Λ_mid, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat,
        Multiset.insert_eq_cons, ← Multiset.singleton_add]
      abel
  have hω_perron : ∀ k : Fin 1, ∀ z ∈ Λ_sub k, ‖z‖ ≤ ω k := by
    intro k z hz
    rcases Fin.eq_zero k with rfl
    dsimp only [Λ_sub] at hz
    simp only [Matrix.cons_val_zero, Multiset.mem_singleton] at hz
    subst hz
    norm_num [ω]
  have hω_mid_perron : ∀ z ∈ Λ_mid, ‖z‖ ≤ ω_mid := by
    intro z hz
    simp only [Λ_mid, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> norm_num [ω_mid]
  have hB : ∃ B : Matrix (Fin (2 * 1 + 1)) (Fin (2 * 1 + 1)) ℝ,
      B.IsCentrosym ∧ (∀ i j, 0 ≤ B i j) ∧ (B.map Complex.ofReal).charpoly.roots = Λ₀ ∧
        ∀ i, B i i = Papers.arxiv_1902_09354.centrosymOddDiag ω ω_mid i := by
    obtain ⟨hBcs, hBnn, -, -, -⟩ := centrosymFinThreeWitness_spec
    refine ⟨centrosymFinThreeWitness, hBcs, hBnn, ?_, fun i ↦ ?_⟩
    · have hB_blk : centrosymFinThreeWitness =
          centrosymOddBlock (Matrix.of fun _ _ : Fin 1 ↦ (2 : ℝ))
            (Matrix.of fun _ _ : Fin 1 ↦ 1) (fun _ ↦ 2) (fun _ ↦ 4) 9 :=
        rfl
      let M_b := centrosymOddBorderLeft (Matrix.of fun _ _ : Fin 1 ↦ (2 : ℝ))
        (Matrix.of fun _ _ : Fin 1 ↦ 1) (fun _ ↦ 2) (fun _ ↦ 4) 9
      let D_b : Matrix (Fin 1) (Fin 1) ℝ :=
        Matrix.of (fun _ _ : Fin 1 ↦ (2 : ℝ)) -
          exchangeMatrix 1 ℝ * Matrix.of (fun _ _ : Fin 1 ↦ 1)
      have hM_b_char : M_b.charpoly =
          (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C 11) := by
        have h0 : finOneSumFinEquiv 1 (Sum.inl 0) = (0 : Fin 2) := by decide
        have h1 : finOneSumFinEquiv 1 (Sum.inr 0) = (1 : Fin 2) := by decide
        have hM00 : M_b 0 0 = 9 := by
          rw [← h0]; exact centrosymOddBorderLeft_apply_inl_inl _ _ _ _ _ 0 0
        have hM01 : M_b 0 1 = Real.sqrt 2 * 4 := by
          rw [← h0, ← h1]; exact centrosymOddBorderLeft_apply_inl_inr _ _ _ _ _ 0 0
        have hM10 : M_b 1 0 = Real.sqrt 2 * 2 := by
          rw [← h1, ← h0]; exact centrosymOddBorderLeft_apply_inr_inl _ _ _ _ _ 0 0
        have hM11 : M_b 1 1 = 3 := by
          rw [← h1]
          have h := centrosymOddBorderLeft_apply_inr_inr (Matrix.of fun _ _ : Fin 1 ↦ (2 : ℝ))
            (Matrix.of fun _ _ : Fin 1 ↦ 1) (fun _ ↦ 2) (fun _ ↦ 4) 9 0 0
          simp only [Matrix.add_apply, Matrix.of_apply, exchangeMatrix_mul_apply] at h
          linarith
        have htr : M_b.trace = 12 := by rw [Matrix.trace_fin_two, hM00, hM11]; norm_num
        have hdet : M_b.det = 11 := by
          rw [Matrix.det_fin_two, hM00, hM01, hM10, hM11]
          have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
          linear_combination -8 * hs2
        rw [charpoly_fin_two, htr, hdet]
        simp only [map_one]
        rw [show (12 : ℝ) = (12 : ℕ) by norm_num, show (11 : ℝ) = (11 : ℕ) by norm_num,
          map_natCast, map_natCast]
        ring
      have hM_b_roots : (M_b.map Complex.ofReal).charpoly.roots = {(11 : ℂ), 1} := by
        simp only [charpoly_map_ofReal, hM_b_char, Polynomial.map_mul, Polynomial.map_sub,
          Polynomial.map_X, Polynomial.map_C, Complex.ofRealHom_eq_coe, Complex.ofReal_one,
          Complex.ofReal_ofNat]
        rw [Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
            (Polynomial.X_sub_C_ne_zero _)),
          Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
        simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
        abel
      have hD_b_eq : D_b = Matrix.of fun _ _ : Fin 1 ↦ (1 : ℝ) := by
        ext a b; fin_cases a; fin_cases b
        simp [D_b, exchangeMatrix_mul_apply]
        norm_num
      have hchar : centrosymFinThreeWitness.charpoly = M_b.charpoly * D_b.charpoly := by
        rw [hB_blk, charpoly_centrosymOddBlock_left]
      rw [roots_map_ofReal_mul centrosymFinThreeWitness M_b D_b hchar, hM_b_roots, hD_b_eq,
        roots_fin_one_map_ofReal 1]
      simp only [Λ₀, Multiset.insert_eq_cons, ← Multiset.singleton_add]
      abel
    · obtain ⟨u, rfl⟩ := (centrosymOddEquiv 1).surjective i
      rcases u with k | (l | k)
      · rcases Subsingleton.elim k 0 with rfl
        rw [centrosymOddDiag_apply_inl]; rfl
      · rcases Subsingleton.elim l 0 with rfl
        rw [centrosymOddDiag_apply_inr_inl]; rfl
      · rcases Subsingleton.elim k 0 with rfl
        rw [centrosymOddDiag_apply_inr_inr]; rfl
  exact Papers.arxiv_1902_09354.isCentrosymNonnegSpectrum_of_odd_partition
    hn hpart hω_nonneg hω_mid_nonneg hΓ hΓ_mid hω_perron hω_mid_perron hB

/-- Non-vacuity witness for the order-four real NIEP equivalence in the nontrivial
two-negative-eigenvalue regime `![5, 1, -3, -3]` (where `1 + (-3) < 0`): `{5, 1, -3, -3}` is
nonnegatively realizable and hence belongs to `IsCentrosymNonnegSpectrum (n := 4)`. -/
theorem Papers.arxiv_1902_09354.thm3_6_fin_four_real_witness :
    Papers.arxiv_1902_09354.IsCentrosymNonnegSpectrum (n := 4) {(5 : ℂ), 1, -3, -3} := by
  let lam : Fin 4 → ℝ := ![5, 1, -3, -3]
  have hmap : (Finset.univ.val.map fun i : Fin 4 ↦ (lam i : ℂ)) = {(5 : ℂ), 1, -3, -3} := by
    rw [show (Finset.univ : Finset (Fin 4)).val = {(0 : Fin 4), 1, 2, 3} from by decide]
    simp [lam, Multiset.insert_eq_cons]
  have hreal : IsNonnegSpectrum (n := 4) (Finset.univ.val.map fun i : Fin 4 ↦ (lam i : ℂ)) := by
    rw [hmap]
    let A₂ : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • Matrix.of ![![0, 1], ![4, 0]]
    let B₂ : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • Matrix.of ![![4, 6], ![6, 1]]
    let M₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3, 1], ![4, 3]]
    let M₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-3, 0], ![0, -3]]
    have hAnn : ∀ i j, 0 ≤ A₂ i j := fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [A₂]
    have hBnn : ∀ i j, 0 ≤ B₂ i j := fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [B₂]
    have hPlus : A₂ + exchangeMatrix 2 ℝ * B₂ = M₁ := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [A₂, B₂, M₁, exchangeMatrix_mul_apply] <;> norm_num
    have hMinus : A₂ - exchangeMatrix 2 ℝ * B₂ = M₂ := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [A₂, B₂, M₂, exchangeMatrix_mul_apply] <;> norm_num
    refine ⟨centrosymEvenBlock A₂ B₂, (centrosymEvenBlock_nonneg_iff A₂ B₂).mpr ⟨hAnn, hBnn⟩, ?_⟩
    have hchar : (centrosymEvenBlock A₂ B₂).charpoly = M₁.charpoly * M₂.charpoly := by
      rw [charpoly_centrosymEvenBlock, hPlus, hMinus]
    have hR1 : (M₁.map Complex.ofReal).charpoly.roots = {(5 : ℂ), 1} := by
      refine roots_fin_two_of_eq ?_
      have h6 : ((3 + 3 : ℝ) : ℂ) = 6 := by norm_num
      have h5 : ((3 * 3 - 1 * 4 : ℝ) : ℂ) = 5 := by norm_num
      rw [h6, h5]
      simp only [map_ofNat, Polynomial.C_1]
      ring
    have hR2 : (M₂.map Complex.ofReal).charpoly.roots = {(-3 : ℂ), -3} := by
      refine roots_fin_two_of_eq ?_
      have hm6 : ((-3 + -3 : ℝ) : ℂ) = -6 := by norm_num
      have h9 : ((-3 * -3 - 0 * 0 : ℝ) : ℂ) = 9 := by norm_num
      rw [hm6, h9]
      simp only [Polynomial.C_neg, map_ofNat]
      ring
    rw [roots_map_ofReal_mul (centrosymEvenBlock A₂ B₂) M₁ M₂ hchar, hR1, hR2]
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
    abel
  have hres :=
    Papers.arxiv_1902_09354.isCentrosymNonnegSpectrum_fin_four_real_of_isNonnegSpectrum lam hreal
  rwa [hmap] at hres

/-- Non-vacuity witness for order-four prescribed-diagonal real centrosymmetric realization:
`(lam₁, lam₂, lam₃, lam₄) = (6, 2, -2, -2)` and `(ω₁, ω₂) = (1, 1)` jointly satisfy all
hypotheses and yield an explicit `4 × 4` nonnegative centrosymmetric realization with constant
diagonal `1`. -/
theorem Papers.arxiv_1902_09354.thm3_7_fin_four_real_diag_witness :
    ∃ C : Matrix (Fin 4) (Fin 4) ℝ,
      C.IsCentrosym ∧ (∀ i j, 0 ≤ C i j) ∧
        (C.map Complex.ofReal).charpoly.roots = {(6 : ℂ), 2, -2, -2} ∧
        ∀ i, C i i = ![1, 1, 1, 1] i := by
  have hres := Papers.arxiv_1902_09354.exists_centrosymNonneg_fin_four_real_diag
    (lam₁ := 6) (lam₂ := 2) (lam₃ := -2) (lam₄ := -2) (ω₁ := 1) (ω₂ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa using hres

end NonVacuityWitnesses

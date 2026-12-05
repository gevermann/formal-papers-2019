module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Innocent Ndikubwayo, "Around a Conjecture
   of K. Tran", arXiv:1910.00278, https://arxiv.org/abs/1910.00278. Original paper copyright (c)
   2019 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1910_00278.Case32
public import Papers.arxiv_1910_00278.Case43

import Mathlib.Tactic

/-!
# Section 5 Examples (Examples 3–6) and Conjecture 2 for `arXiv:1910.00278`

This module formalizes Section 5 of Innocent Ndikubwayo's *Around a Conjecture of K. Tran*
(`arXiv:1910.00278v1`) under standard Lean axioms:

1. **General nonvanishing, positive-degree, root-existence, and zero-locus theorems** for
   explicit polynomial pairs `(A, B)`:
   - `example32_root_properties` for `(k, l) = (3, 2)`.
   - `example43_root_properties` for `(k, l) = (4, 3)`.
2. **Concrete Section 5 Examples (compiled Examples 3–6)**:
   - `example_1` (Example 3): `A = X + C 5`, `B = -X ^ 2 + C 2 * X + C 5`, `(k, l) = (3, 2)`,
     covering `n ∈ {30, 70}` and every `n` with `0 < n / 2 - (n + 2) / 3`.
   - `example_2` (Example 4): `A = X ^ 3 - X + C 6`, `B = -X ^ 2 + C 7 * X - C 5`,
     `(k, l) = (3, 2)`, covering `n ∈ {120, 200}` and every `n` with `0 < n / 2 - (n + 2) / 3`.
   - `example_3` (Example 5): `A = X ^ 2 + 1`, `B = X ^ 3 - 1`, `(k, l) = (4, 3)`,
     covering `n ∈ {40, 70}` and every `n` with `0 < n / 3 - (n + 3) / 4`.
   - `example_4` (Example 6): `A = C 7 * X ^ 5 - C 2 * X + C Complex.I`,
     `B = -X ^ 2 - C 2 * X + C 5`, `(k, l) = (4, 3)`, covering `n ∈ {50, 150}` and every `n`
     with `0 < n / 3 - (n + 3) / 4`.
3. **Conjecture 2 (Ndikubwayo's sign conjecture)**:
   - `conjecture_Inn_iff_ndikubwayoSignConjecture`: exact equivalence between the parity-split
     `(a)`/`(b)` formulation (`l > 1`) and `Polynomial.NdikubwayoSignConjecture`.

## Source correspondence

- `After_Review-6-clean.tex` (`arXiv:1910.00278v1`), Section 5:
  - Example 3 (`P_{30}`, `P_{70}`): `example_1`.
  - Example 4 (`P_{120}`, `P_{200}`): `example_2`.
  - Example 5 (`P_{40}`, `P_{70}`): `example_3`.
  - Example 6 (`P_{50}`, `P_{150}`): `example_4`.
  - Conjecture 2: `conjecture_Inn_iff_ndikubwayoSignConjecture`.
-/

public section

namespace Papers.arxiv_1910_00278

open Polynomial

section ExampleHelpers

private lemma natDegree_pos_of_ne_zero_of_isRoot {P : ℂ[X]} (hP : P ≠ 0) {z : ℂ}
    (hz : P.IsRoot z) : 0 < P.natDegree := by
  by_contra h0
  have hdeg0 : P.natDegree = 0 := Nat.eq_zero_of_not_pos h0
  have hC : P = C (P.coeff 0) := eq_C_of_natDegree_eq_zero hdeg0
  have hc0 : P.coeff 0 ≠ 0 := fun hc ↦ hP (by rw [hC, hc, map_zero])
  have hev : P.eval z = P.coeff 0 := by conv_lhs => rw [hC, eval_C]
  exact hc0 (hev.symm.trans hz.eq_zero)

/-- General root-existence, positive-degree, nonvanishing, and `(3, 2)` zero-locus theorem for an
explicit polynomial pair `(A, B)`. -/
theorem example32_root_properties (A B : ℂ[X]) {n : ℕ} (hdeg : 0 < n / 2 - (n + 2) / 3)
    (z₀ : ℂ) (hAz₀ : A.eval z₀ ≠ 0) (hBz₀ : B.eval z₀ ≠ 0)
    (him₀ : (B.eval z₀ ^ 3 / A.eval z₀ ^ 2).im ≠ 0)
    (hcop : ∀ z : ℂ, A.eval z = 0 → B.eval z = 0 → False)
    (hpoly_deg : ∀ r : ℝ, 0 < r → 0 < (B ^ 3 - C (r : ℂ) * A ^ 2).natDegree) :
    threeTermRecSeq A B 3 2 n ≠ 0 ∧
      0 < (threeTermRecSeq A B 3 2 n).natDegree ∧
      (∃ z : ℂ, (threeTermRecSeq A B 3 2 n).IsRoot z ∧ A.eval z ≠ 0 ∧ B.eval z ≠ 0) ∧
      ∀ z : ℂ, (threeTermRecSeq A B 3 2 n).IsRoot z → A.eval z ≠ 0 → B.eval z ≠ 0 →
        (B.eval z ^ 3 / A.eval z ^ 2).im = 0 ∧ 0 ≤ (B.eval z ^ 3 / A.eval z ^ 2).re := by
  have hn : n ≠ 1 := by omega
  have hP_ne : threeTermRecSeq A B 3 2 n ≠ 0 := by
    intro h0
    have hz₀ : (threeTermRecSeq A B 3 2 n).IsRoot z₀ := by rw [IsRoot.def, h0, eval_zero]
    exact him₀ (thm_32_of_ne_one hn hz₀ hAz₀ hBz₀).1
  let HC : ℂ[X] := (H32 n).map Complex.ofRealHom
  have hHC_deg_pos : 0 < HC.natDegree := by
    dsimp [HC]
    rw [natDegree_map_eq_of_injective Complex.ofReal_injective, H32_natDegree hn]
    exact hdeg
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_root HC (natDegree_pos_iff_degree_pos.mp hHC_deg_pos).ne'
  obtain ⟨r, hr_pos, hu_eq⟩ := H32_root_mem_Ioi hn hu
  have hr_root : (H32 n).IsRoot r := by
    have hev : (((H32 n).eval r : ℝ) : ℂ) = 0 := by
      rw [← Complex.ofRealHom_eq_coe, ← eval_map_apply, Complex.ofRealHom_eq_coe, ← hu_eq]
      exact hu.eq_zero
    exact Complex.ofReal_injective hev
  let Q : ℂ[X] := B ^ 3 - C (r : ℂ) * A ^ 2
  have hQ_deg : Q.degree ≠ 0 := (natDegree_pos_iff_degree_pos.mp (hpoly_deg r hr_pos)).ne'
  obtain ⟨z, hzQ⟩ := IsAlgClosed.exists_root Q hQ_deg
  have hBz_eq : B.eval z ^ 3 = (r : ℂ) * A.eval z ^ 2 := by
    have h0 := hzQ.eq_zero
    dsimp [Q] at h0
    simp only [eval_sub, eval_pow, eval_mul, eval_C] at h0
    exact sub_eq_zero.mp h0
  have hAz : A.eval z ≠ 0 := by
    intro hA0
    rw [hA0, zero_pow (by decide), mul_zero] at hBz_eq
    exact hcop z hA0 (by by_contra hB; exact pow_ne_zero 3 hB hBz_eq)
  have hBz : B.eval z ≠ 0 := by
    intro hB0
    rw [hB0, zero_pow (by decide)] at hBz_eq
    have hmul : (r : ℂ) * A.eval z ^ 2 ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne') (pow_ne_zero 2 hAz)
    exact hmul hBz_eq.symm
  obtain ⟨ζ, hζ3⟩ := IsAlgClosed.exists_pow_nat_eq (A.eval z) (by norm_num : 0 < 3)
  have hζ0 : ζ ≠ 0 := fun h0 ↦ hAz (by rw [h0, zero_pow (by decide)] at hζ3; exact hζ3.symm)
  let w : ℂ := B.eval z / ζ ^ 2
  have hw3 : w ^ 3 = (r : ℂ) := by
    dsimp [w]
    rw [div_pow, ← pow_mul, show 2 * 3 = 3 * 2 by rfl, pow_mul, hζ3, hBz_eq,
      mul_div_cancel_right₀ _ (pow_ne_zero 2 hAz)]
  have hzP : (threeTermRecSeq A B 3 2 n).IsRoot z := by
    rw [IsRoot.def, threeTermRecSeq_eval, threeTermRecSeq_const_scale hζ0 hζ3 2 n,
      threeTermRecSeq_one_three_two_eq w hn, hw3]
    have hHC_r : ((H32 n).map Complex.ofRealHom).eval (r : ℂ) = 0 := by
      rw [← Complex.ofRealHom_eq_coe, eval_map_apply, hr_root.eq_zero, map_zero]
    rw [hHC_r, mul_zero, mul_zero]
  exact ⟨hP_ne, natDegree_pos_of_ne_zero_of_isRoot hP_ne hzP, ⟨z, hzP, hAz, hBz⟩,
    fun w' hw' hAw hBw ↦ thm_32_of_ne_one hn hw' hAw hBw⟩

/-- General root-existence, positive-degree, nonvanishing, and `(4, 3)` zero-locus theorem for an
explicit polynomial pair `(A, B)`. -/
theorem example43_root_properties (A B : ℂ[X]) {n : ℕ} (hdeg : 0 < n / 3 - (n + 3) / 4)
    (z₀ : ℂ) (hAz₀ : A.eval z₀ ≠ 0) (hBz₀ : B.eval z₀ ≠ 0)
    (him₀ : (B.eval z₀ ^ 4 / A.eval z₀ ^ 3).im ≠ 0)
    (hcop : ∀ z : ℂ, A.eval z = 0 → B.eval z = 0 → False)
    (hpoly_deg : ∀ r : ℝ, 0 < r → 0 < (B ^ 4 - C (r : ℂ) * A ^ 3).natDegree) :
    threeTermRecSeq A B 4 3 n ≠ 0 ∧
      0 < (threeTermRecSeq A B 4 3 n).natDegree ∧
      (∃ z : ℂ, (threeTermRecSeq A B 4 3 n).IsRoot z ∧ A.eval z ≠ 0 ∧ B.eval z ≠ 0) ∧
      ∀ z : ℂ, (threeTermRecSeq A B 4 3 n).IsRoot z → A.eval z ≠ 0 → B.eval z ≠ 0 →
        (B.eval z ^ 4 / A.eval z ^ 3).im = 0 ∧ 0 ≤ (B.eval z ^ 4 / A.eval z ^ 3).re := by
  have hn : n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 5 := ⟨by omega, by omega, by omega⟩
  have hP_ne : threeTermRecSeq A B 4 3 n ≠ 0 := by
    intro h0
    have hz₀ : (threeTermRecSeq A B 4 3 n).IsRoot z₀ := by rw [IsRoot.def, h0, eval_zero]
    exact him₀ (thm_43_of_ne hn hz₀ hAz₀ hBz₀).1
  let HC : ℂ[X] := (H43 n).map Complex.ofRealHom
  have hHC_deg_pos : 0 < HC.natDegree := by
    dsimp [HC]
    rw [natDegree_map_eq_of_injective Complex.ofReal_injective, H43_natDegree hn]
    exact hdeg
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_root HC (natDegree_pos_iff_degree_pos.mp hHC_deg_pos).ne'
  obtain ⟨r, hr_pos, _, hr_root⟩ := H43_complex_root_mem_Ioi hn hu
  let Q : ℂ[X] := B ^ 4 - C (r : ℂ) * A ^ 3
  have hQ_deg : Q.degree ≠ 0 := (natDegree_pos_iff_degree_pos.mp (hpoly_deg r hr_pos)).ne'
  obtain ⟨z, hzQ⟩ := IsAlgClosed.exists_root Q hQ_deg
  have hBz_eq : B.eval z ^ 4 = (r : ℂ) * A.eval z ^ 3 := by
    have h0 := hzQ.eq_zero
    dsimp [Q] at h0
    simp only [eval_sub, eval_pow, eval_mul, eval_C] at h0
    exact sub_eq_zero.mp h0
  have hAz : A.eval z ≠ 0 := by
    intro hA0
    rw [hA0, zero_pow (by decide), mul_zero] at hBz_eq
    exact hcop z hA0 (by by_contra hB; exact pow_ne_zero 4 hB hBz_eq)
  have hBz : B.eval z ≠ 0 := by
    intro hB0
    rw [hB0, zero_pow (by decide)] at hBz_eq
    have hmul : (r : ℂ) * A.eval z ^ 3 ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne') (pow_ne_zero 3 hAz)
    exact hmul hBz_eq.symm
  obtain ⟨ζ, hζ4⟩ := IsAlgClosed.exists_pow_nat_eq (A.eval z) (by norm_num : 0 < 4)
  have hζ0 : ζ ≠ 0 := fun h0 ↦ hAz (by rw [h0, zero_pow (by decide)] at hζ4; exact hζ4.symm)
  let w : ℂ := B.eval z / ζ ^ 3
  have hw4 : w ^ 4 = (r : ℂ) := by
    dsimp [w]
    rw [div_pow, ← pow_mul, show 3 * 4 = 4 * 3 by rfl, pow_mul, hζ4, hBz_eq,
      mul_div_cancel_right₀ _ (pow_ne_zero 3 hAz)]
  have hzP : (threeTermRecSeq A B 4 3 n).IsRoot z := by
    rw [IsRoot.def, threeTermRecSeq_eval, threeTermRecSeq_const_scale hζ0 hζ4 3 n,
      threeTermRecSeq_one_four_three_eq w hn, hw4]
    have hHC_r : ((H43 n).map Complex.ofRealHom).eval (r : ℂ) = 0 := by
      rw [← Complex.ofRealHom_eq_coe, eval_map_apply, hr_root.eq_zero, map_zero]
    rw [hHC_r, mul_zero, mul_zero]
  exact ⟨hP_ne, natDegree_pos_of_ne_zero_of_isRoot hP_ne hzP, ⟨z, hzP, hAz, hBz⟩,
    fun w' hw' hAw hBw ↦ thm_43_of_ne hn hw' hAw hBw⟩

end ExampleHelpers

section ConcreteExamples

/-- **Example 3 (`Section 5`)**: for `k = 3`, `l = 2`, `A = X + C 5`, and
`B = -X ^ 2 + C 2 * X + C 5`, whenever `n ∈ ({30, 70} : Set ℕ)` or `0 < n / 2 - (n + 2) / 3`,
`P_n` is nonzero of positive degree, admits a non-degenerate root, and sends all such roots onto
`(B^3 / A^2).im = 0` with `0 ≤ (B^3 / A^2).re`. -/
theorem example_1 {n : ℕ} (hn : n ∈ ({30, 70} : Set ℕ) ∨ 0 < n / 2 - (n + 2) / 3) :
    let A : ℂ[X] := X + C 5; let B : ℂ[X] := -X ^ 2 + C 2 * X + C 5
    threeTermRecSeq A B 3 2 n ≠ 0 ∧ 0 < (threeTermRecSeq A B 3 2 n).natDegree ∧
      (∃ z : ℂ, (threeTermRecSeq A B 3 2 n).IsRoot z ∧ A.eval z ≠ 0 ∧ B.eval z ≠ 0) ∧
      ∀ z : ℂ, (threeTermRecSeq A B 3 2 n).IsRoot z → A.eval z ≠ 0 → B.eval z ≠ 0 →
        (B.eval z ^ 3 / A.eval z ^ 2).im = 0 ∧ 0 ≤ (B.eval z ^ 3 / A.eval z ^ 2).re := by
  have hdeg : 0 < n / 2 - (n + 2) / 3 := by
    rcases hn with (rfl | rfl) | h
    · decide
    · decide
    · exact h
  let A : ℂ[X] := X + C 5; let B : ℂ[X] := -X ^ 2 + C 2 * X + C 5
  have hB_deg : B.natDegree = 2 := by
    refine le_antisymm (by dsimp [B]; compute_degree!) (le_natDegree_of_ne_zero ?_)
    dsimp [B]
    simp only [coeff_X_pow, coeff_C_mul_X, coeff_C]
    norm_num
  have hB_lc : B.leadingCoeff = -1 := by
    rw [leadingCoeff, hB_deg]
    dsimp [B]
    simp only [coeff_X_pow, coeff_C_mul_X, coeff_C]
    norm_num
  refine example32_root_properties A B hdeg Complex.I ?_ ?_ ?_ ?_ ?_
  · dsimp [A]; simp [Complex.ext_iff]
  · dsimp [B]; simp [Complex.ext_iff]
  · dsimp [A, B]
    simp only [eval_add, eval_neg, eval_pow, eval_mul, eval_X, eval_C]
    rw [Complex.div_im, Complex.normSq_apply]
    simp [pow_succ]
    norm_num
  · intro z hAz hBz
    dsimp [A, B] at hAz hBz
    simp only [eval_add, eval_neg, eval_pow, eval_mul, eval_X, eval_C] at hAz hBz
    have hz : z = -5 := by linear_combination hAz
    rw [hz] at hBz; norm_num at hBz
  · intro r _
    have hB3_deg : (B ^ 3).natDegree = 6 := by
      rw [natDegree_pow' (by rw [hB_lc]; norm_num), hB_deg]
    have hA_le : (C (r : ℂ) * A ^ 2).natDegree ≤ 2 := by dsimp [A]; compute_degree!
    rw [natDegree_sub_eq_left_of_natDegree_lt (hB3_deg ▸ lt_of_le_of_lt hA_le (by decide)),
      hB3_deg]
    decide

/-- **Example 4 (`Section 5`)**: for `k = 3`, `l = 2`, `A = X ^ 3 - X + C 6`, and
`B = -X ^ 2 + C 7 * X - C 5`, whenever `n ∈ ({120, 200} : Set ℕ)` or `0 < n / 2 - (n + 2) / 3`,
`P_n` is nonzero of positive degree, admits a non-degenerate root, and sends all such roots onto
`(B^3 / A^2).im = 0` with `0 ≤ (B^3 / A^2).re`. -/
theorem example_2 {n : ℕ} (hn : n ∈ ({120, 200} : Set ℕ) ∨ 0 < n / 2 - (n + 2) / 3) :
    let A : ℂ[X] := X ^ 3 - X + C 6; let B : ℂ[X] := -X ^ 2 + C 7 * X - C 5
    threeTermRecSeq A B 3 2 n ≠ 0 ∧ 0 < (threeTermRecSeq A B 3 2 n).natDegree ∧
      (∃ z : ℂ, (threeTermRecSeq A B 3 2 n).IsRoot z ∧ A.eval z ≠ 0 ∧ B.eval z ≠ 0) ∧
      ∀ z : ℂ, (threeTermRecSeq A B 3 2 n).IsRoot z → A.eval z ≠ 0 → B.eval z ≠ 0 →
        (B.eval z ^ 3 / A.eval z ^ 2).im = 0 ∧ 0 ≤ (B.eval z ^ 3 / A.eval z ^ 2).re := by
  have hdeg : 0 < n / 2 - (n + 2) / 3 := by
    rcases hn with (rfl | rfl) | h
    · decide
    · decide
    · exact h
  let A : ℂ[X] := X ^ 3 - X + C 6; let B : ℂ[X] := -X ^ 2 + C 7 * X - C 5
  have hA_deg : A.natDegree = 3 := by
    refine le_antisymm (by dsimp [A]; compute_degree!) (le_natDegree_of_ne_zero ?_)
    dsimp [A]
    simp only [coeff_X_pow, coeff_X, coeff_C]
    norm_num
  have hA_lc : A.leadingCoeff = 1 := by
    rw [leadingCoeff, hA_deg]
    dsimp [A]
    simp only [coeff_X_pow, coeff_X, coeff_C]
    norm_num
  have hB_deg : B.natDegree = 2 := by
    refine le_antisymm (by dsimp [B]; compute_degree!) (le_natDegree_of_ne_zero ?_)
    dsimp [B]
    simp only [coeff_X_pow, coeff_C_mul_X, coeff_C]
    norm_num
  have hB_lc : B.leadingCoeff = -1 := by
    rw [leadingCoeff, hB_deg]
    dsimp [B]
    simp only [coeff_X_pow, coeff_C_mul_X, coeff_C]
    norm_num
  refine example32_root_properties A B hdeg Complex.I ?_ ?_ ?_ ?_ ?_
  · dsimp [A]; simp [Complex.ext_iff]
  · dsimp [B]; simp [Complex.ext_iff]
  · dsimp [A, B]
    simp only [eval_add, eval_sub, eval_neg, eval_pow, eval_mul, eval_X, eval_C]
    rw [Complex.div_im, Complex.normSq_apply]
    simp only [pow_succ]
    norm_num
  · intro z hAz hBz
    dsimp [A, B] at hAz hBz
    simp only [eval_add, eval_sub, eval_neg, eval_pow, eval_mul, eval_X, eval_C] at hAz hBz
    have hlin : 43 * z - 29 = 0 := by linear_combination hAz + (z + 7) * hBz
    have hz : z = 29 / 43 := eq_div_of_mul_eq (by norm_num) (by linear_combination hlin)
    rw [hz] at hBz; norm_num at hBz
  · intro r hr_pos
    have hB3_deg : (B ^ 3).natDegree = 6 := by
      rw [natDegree_pow' (by rw [hB_lc]; norm_num), hB_deg]
    have hB3_lc : (B ^ 3).coeff 6 = -1 := by
      rw [← hB3_deg, ← leadingCoeff, leadingCoeff_pow, hB_lc]; norm_num
    have hA2_deg : (A ^ 2).natDegree = 6 := by
      rw [natDegree_pow' (by rw [hA_lc]; norm_num), hA_deg]
    have hA2_lc : (A ^ 2).coeff 6 = 1 := by
      rw [← hA2_deg, ← leadingCoeff, leadingCoeff_pow, hA_lc]; norm_num
    refine lt_of_lt_of_le (by decide : 0 < 6) (le_natDegree_of_ne_zero ?_)
    rw [coeff_sub, coeff_C_mul, hB3_lc, hA2_lc, mul_one]
    intro hc0
    have hre := congrArg Complex.re hc0
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re, Complex.ofReal_re,
      Complex.zero_re] at hre
    linarith

/-- **Example 5 (`Section 5`)**: for `k = 4`, `l = 3`, `A = X ^ 2 + 1`, and `B = X ^ 3 - 1`,
whenever `n ∈ ({40, 70} : Set ℕ)` or `0 < n / 3 - (n + 3) / 4`, `P_n` is nonzero of positive
degree, admits a non-degenerate root, and sends all such roots onto `(B^4 / A^3).im = 0` with
`0 ≤ (B^4 / A^3).re`. -/
theorem example_3 {n : ℕ} (hn : n ∈ ({40, 70} : Set ℕ) ∨ 0 < n / 3 - (n + 3) / 4) :
    let A : ℂ[X] := X ^ 2 + 1; let B : ℂ[X] := X ^ 3 - 1
    threeTermRecSeq A B 4 3 n ≠ 0 ∧ 0 < (threeTermRecSeq A B 4 3 n).natDegree ∧
      (∃ z : ℂ, (threeTermRecSeq A B 4 3 n).IsRoot z ∧ A.eval z ≠ 0 ∧ B.eval z ≠ 0) ∧
      ∀ z : ℂ, (threeTermRecSeq A B 4 3 n).IsRoot z → A.eval z ≠ 0 → B.eval z ≠ 0 →
        (B.eval z ^ 4 / A.eval z ^ 3).im = 0 ∧ 0 ≤ (B.eval z ^ 4 / A.eval z ^ 3).re := by
  have hdeg : 0 < n / 3 - (n + 3) / 4 := by
    rcases hn with (rfl | rfl) | h
    · decide
    · decide
    · exact h
  let A : ℂ[X] := X ^ 2 + 1; let B : ℂ[X] := X ^ 3 - 1
  have hB_deg : B.natDegree = 3 := by
    refine le_antisymm (by dsimp [B]; compute_degree!) (le_natDegree_of_ne_zero ?_)
    dsimp [B]
    simp only [coeff_X_pow, coeff_one]
    norm_num
  have hB_lc : B.leadingCoeff = 1 := by
    rw [leadingCoeff, hB_deg]
    dsimp [B]
    simp only [coeff_X_pow, coeff_one]
    norm_num
  refine example43_root_properties A B hdeg (2 * Complex.I) ?_ ?_ ?_ ?_ ?_
  · dsimp [A]; simp [mul_pow, Complex.I_sq]; norm_num
  · dsimp [B]; simp [Complex.ext_iff, pow_succ]
  · dsimp [A, B]
    simp only [eval_add, eval_sub, eval_pow, eval_X, eval_one]
    rw [Complex.div_im, Complex.normSq_apply]
    simp only [mul_pow, pow_succ]
    norm_num
  · intro z hAz hBz
    dsimp [A, B] at hAz hBz
    simp only [eval_add, eval_sub, eval_pow, eval_X, eval_one] at hAz hBz
    have hlin : -z - 1 = 0 := by linear_combination hBz - z * hAz
    have hz : z = -1 := by linear_combination -hlin
    rw [hz] at hAz; norm_num at hAz
  · intro r _
    have hB4_deg : (B ^ 4).natDegree = 12 := by
      rw [natDegree_pow' (by rw [hB_lc]; norm_num), hB_deg]
    have hA_le : (C (r : ℂ) * A ^ 3).natDegree ≤ 6 := by dsimp [A]; compute_degree!
    rw [natDegree_sub_eq_left_of_natDegree_lt (hB4_deg ▸ lt_of_le_of_lt hA_le (by decide)),
      hB4_deg]
    decide

/-- **Example 6 (`Section 5`)**: for `k = 4`, `l = 3`,
`A = C 7 * X ^ 5 - C 2 * X + C Complex.I`, and `B = -X ^ 2 - C 2 * X + C 5`, whenever
`n ∈ ({50, 150} : Set ℕ)` or `0 < n / 3 - (n + 3) / 4`, `P_n` is nonzero of positive degree,
admits a non-degenerate root, and sends all such roots onto `(B^4 / A^3).im = 0` with
`0 ≤ (B^4 / A^3).re`. -/
theorem example_4 {n : ℕ} (hn : n ∈ ({50, 150} : Set ℕ) ∨ 0 < n / 3 - (n + 3) / 4) :
    let A : ℂ[X] := C 7 * X ^ 5 - C 2 * X + C Complex.I
    let B : ℂ[X] := -X ^ 2 - C 2 * X + C 5
    threeTermRecSeq A B 4 3 n ≠ 0 ∧ 0 < (threeTermRecSeq A B 4 3 n).natDegree ∧
      (∃ z : ℂ, (threeTermRecSeq A B 4 3 n).IsRoot z ∧ A.eval z ≠ 0 ∧ B.eval z ≠ 0) ∧
      ∀ z : ℂ, (threeTermRecSeq A B 4 3 n).IsRoot z → A.eval z ≠ 0 → B.eval z ≠ 0 →
        (B.eval z ^ 4 / A.eval z ^ 3).im = 0 ∧ 0 ≤ (B.eval z ^ 4 / A.eval z ^ 3).re := by
  have hdeg : 0 < n / 3 - (n + 3) / 4 := by
    rcases hn with (rfl | rfl) | h
    · decide
    · decide
    · exact h
  let A : ℂ[X] := C 7 * X ^ 5 - C 2 * X + C Complex.I
  let B : ℂ[X] := -X ^ 2 - C 2 * X + C 5
  have hA_deg : A.natDegree = 5 := by
    refine le_antisymm (by dsimp [A]; compute_degree!) (le_natDegree_of_ne_zero ?_)
    dsimp [A]
    simp only [coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
    norm_num
  have hA_lc : A.leadingCoeff = 7 := by
    rw [leadingCoeff, hA_deg]
    dsimp [A]
    simp only [coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
    norm_num
  refine example43_root_properties A B hdeg 0 ?_ ?_ ?_ ?_ ?_
  · dsimp [A]; simp
  · dsimp [B]; simp
  · dsimp [A, B]; simp [Complex.div_im, Complex.normSq_apply]; norm_num
  · intro z hAz hBz
    dsimp [A, B] at hAz hBz
    simp only [eval_add, eval_sub, eval_neg, eval_pow, eval_mul, eval_X, eval_C] at hAz hBz
    have hz2 : z ^ 2 = -2 * z + 5 := by linear_combination -hBz
    have hz5 : z ^ 5 = 101 * z - 140 := by
      calc z ^ 5 = (z ^ 2) ^ 2 * z := by ring
        _ = (-2 * z + 5) ^ 2 * z := by rw [hz2]
        _ = 4 * (z ^ 2 * z) - 20 * z ^ 2 + 25 * z := by ring
        _ = 4 * ((-2 * z + 5) * z) - 20 * (-2 * z + 5) + 25 * z := by rw [hz2]
        _ = -8 * z ^ 2 + 85 * z - 100 := by ring
        _ = -8 * (-2 * z + 5) + 85 * z - 100 := by rw [hz2]
        _ = 101 * z - 140 := by ring
    rw [hz5] at hAz
    have hz_eq : z = (980 - Complex.I) / 705 := by
      apply eq_div_of_mul_eq (by norm_num)
      linear_combination hAz
    rw [hz_eq] at hBz
    have him := congrArg Complex.im hBz
    simp [sq] at him
    norm_num at him
  · intro r hr_pos
    have hA3_deg : (A ^ 3).natDegree = 15 := by
      rw [natDegree_pow' (by rw [hA_lc]; norm_num), hA_deg]
    have hr_c : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    have hCA_deg : (C (r : ℂ) * A ^ 3).natDegree = 15 := by
      rw [natDegree_C_mul hr_c, hA3_deg]
    have hB4_le : (B ^ 4).natDegree ≤ 8 := by dsimp [B]; compute_degree!
    rw [natDegree_sub_eq_right_of_natDegree_lt (hCA_deg ▸ lt_of_le_of_lt hB4_le (by decide)),
      hCA_deg]
    decide

end ConcreteExamples

section ConjectureInn

/-- Equivalence between `Polynomial.NdikubwayoSignConjecture` (`l ≥ 2`, `l < k`, `Nat.Coprime k l`)
and the explicit `(a)`/`(b)` sign cases stated in Conjecture 2 (with the required
`P_n ≠ 0` Frobenius-gap hypothesis). -/
theorem conjecture_Inn_iff_ndikubwayoSignConjecture :
    NdikubwayoSignConjecture ↔
      ∀ k l : ℕ, 2 ≤ l → l < k → Nat.Coprime k l →
        ∀ (A B : ℂ[X]) (n : ℕ) (z : ℂ),
          threeTermRecSeq A B k l n ≠ 0 → (threeTermRecSeq A B k l n).IsRoot z →
            A.eval z ≠ 0 → B.eval z ≠ 0 →
              (B.eval z ^ k / A.eval z ^ l).im = 0 ∧
                (Even k → 0 ≤ (B.eval z ^ k / A.eval z ^ l).re) ∧
                (Odd k → Odd l → 0 ≤ -(B.eval z ^ k / A.eval z ^ l).re) ∧
                (Odd k → Even l → 0 ≤ (B.eval z ^ k / A.eval z ^ l).re) := by
  rw [ndikubwayoSignConjecture_def]
  refine forall₄_congr fun k l _ _ ↦ forall_congr' fun _ ↦ ?_
  exact ndikubwayoSignConjectureAt_iff_cases k l

end ConjectureInn

end Papers.arxiv_1910_00278

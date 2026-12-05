module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Innocent Ndikubwayo, "Around a Conjecture
   of K. Tran", arXiv:1910.00278, https://arxiv.org/abs/1910.00278. Original paper copyright (c)
   2019 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1910_00278.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic

/-!
# Statement Discrepancies and Counterexamples for `arXiv:1910.00278`

This module formalizes concrete counterexamples on genuine polynomial and complex carriers, under
standard Lean axioms, documenting statement discrepancies and missing hypotheses in Innocent
Ndikubwayo's *Around a Conjecture of K. Tran* (`arXiv:1910.00278v1`):

1. **Resultant symmetry sign and spurious `B ^ (l - 1)` / rational sign discrepancies**:
   - `errata_resultant_comm_sign`: `P = X`, `Q = X - 1` witness showing that Equation (2.1) omits
     the `(-1) ^ (P.natDegree * Q.natDegree)` factor (`P.resultant Q 1 1 = -1 ≠ 1`).
   - `errata_ipt1_and_corr_counterexample`: at `(k, l) = (3, 2)`, `A = 1`, `B = 2`, `q = 2`, the
     true $q$-discriminant is `-631`, whereas both unadjusted formulas evaluate to `-1262`.
   - `errata_case43_qdiscr_and_ratio_sign`: at `(k, l) = (4, 3)`, `A = 1`, `B = 2`, `q = 2`, the
     true $q$-discriminant is `6721` (not `26884`), and `(q^4 - 1)^4 / ((q^3 - 1)^3 * (q^3 - q^4))`
     has opposite sign (`-50625 / 2744`) to `ratio43 q` (`+50625 / 2744`).
2. **Frobenius gaps (`P_n = 0` identically)**:
   - `errata_shapiro_conjecture_unrestricted_false` and
     `errata_shapiro_conjecture_coprime_unrestricted_false`: omitting `P_n ≠ 0` fails at `n = 1`
     via `exists_counterexample_at_one_of_two_le`.
   - `errata_case32_n_one_counterexample`: `(3, 2)` witness at `n = 1` with `A = X + C 1`,
     `B = X + C (exp (I * π / 6))`, `z = 0`.
   - `errata_case43_frobenius_gap_counterexample`: `(4, 3)` witness across `n ∈ ({1, 2, 5} : Set ℕ)`
     with `A = X + C 1`, `B = X + C (exp (I * π / 8))`, `z = 0`.
3. **Missing hypotheses (`ξ₂ ≠ ξ₃` and `n ≥ 3`) for the `(3, 2)` root-ratio curve**:
   - `errata_kab1_equal_roots_counterexample` and `errata_kab1_equal_roots_false`: `ξ₂ = ξ₃ = -1/2`
     satisfies the hypotheses for every `n ≥ 1`, yet `-1/2 ∉ Gamma32`.
   - `errata_kab1_n_two_counterexample`: at `n = 2`, `ξ₂ = 2`, `ξ₃ = -3` satisfy all algebraic
     hypotheses (both quotients equal `7`), yet neither point lies on `Gamma32`.
4. **Upper bound `ratio43 q ≤ 256 / 27` on `C4 ∪ C5` and `(4, 3)` root-ratio counterexample**:
   - `ratio43_re_le_256_div_27_of_mem_C4_or_C5`: `ratio43 q` is real and `≤ 256 / 27` on `C4 ∪ C5`.
   - `errata_kab_n18_counterexample`: at `n = 18`, `A = 1`, `B = X`, `z₀ = 10 ^ (1 / 4)`, `P_18` is
     nonzero with `P_18(z₀) = 0`, `B(z₀)^4 / A(z₀)^3 = 10`, `discr D = -14 ≠ 0`, and every distinct
     root quotient `t_i / t_j` lies outside `C4 ∪ C5`.

## Source correspondence

- `After_Review-6-clean.tex` (`arXiv:1910.00278v1`):
  - Equation (2.1) in Section 2: `errata_resultant_comm_sign`.
  - Theorem 5 & Corollary 1: `errata_ipt1_and_corr_counterexample`.
  - Section 4 (Theorem 10) `(4, 3)` $q$-discriminant and rational-function sign:
    `errata_case43_qdiscr_and_ratio_sign`.
  - Conjecture 1, Theorem 8, and Theorem 10 without `P_n ≠ 0`:
    `errata_shapiro_conjecture_unrestricted_false`, `errata_case32_n_one_counterexample`,
    `errata_case43_frobenius_gap_counterexample`.
  - Lemma 7: `errata_kab1_equal_roots_counterexample`,
    `errata_kab1_n_two_counterexample`.
  - Lemma 9: `ratio43_re_le_256_div_27_of_mem_C4_or_C5`, `errata_kab_n18_counterexample`.
-/

public section

namespace Papers.arxiv_1910_00278

open Polynomial

/-! ### 1. Resultant Sign, Spurious `B ^ (l - 1)`, and Rational-Map Sign Discrepancies -/

section QDiscrErrata

/-- Counterexample showing that Equation (2.1) in Section 2 omits the sign `(-1) ^ (deg P * deg Q)`:
for `P = X` and `Q = X - 1`, `P.resultant Q 1 1 = P.leadingCoeff ^ 1 * Q.eval 0 = -1`, whereas
`Q.leadingCoeff ^ 1 * P.eval 1 = 1`. -/
theorem errata_resultant_comm_sign :
    ∃ (P Q : ℂ[X]) (x : Fin P.natDegree → ℂ) (y : Fin Q.natDegree → ℂ),
      P = X ∧ Q = X - 1 ∧
      P.natDegree = 1 ∧ Q.natDegree = 1 ∧
      IsRootEnumeration P x ∧ IsRootEnumeration Q y ∧
      P.resultant Q P.natDegree Q.natDegree = -1 ∧
      P.leadingCoeff ^ Q.natDegree * ∏ i : Fin P.natDegree, Q.eval (x i) = -1 ∧
      Q.leadingCoeff ^ P.natDegree * ∏ j : Fin Q.natDegree, P.eval (y j) = 1 ∧
      P.leadingCoeff ^ Q.natDegree * ∏ i : Fin P.natDegree, Q.eval (x i) ≠
        Q.leadingCoeff ^ P.natDegree * ∏ j : Fin Q.natDegree, P.eval (y j) := by
  let P : ℂ[X] := X
  let Q : ℂ[X] := X - 1
  have hx : IsRootEnumeration P (fun _ : Fin P.natDegree ↦ (0 : ℂ)) := by
    rw [isRootEnumeration_iff, Algebra.algebraMap_self, Polynomial.map_id]
    have hP0 : (X : ℂ[X]) = X - C 0 := by simp
    have hroots : P.roots = {0} := by
      dsimp [P]; rw [hP0, roots_X_sub_C]
    rw [hroots, show P.natDegree = 1 from natDegree_X]
    simp [Finset.univ_unique]
  have hy : IsRootEnumeration Q (fun _ : Fin Q.natDegree ↦ (1 : ℂ)) := by
    rw [isRootEnumeration_iff, Algebra.algebraMap_self, Polynomial.map_id]
    have hroots : Q.roots = {1} := by
      dsimp [Q]; rw [show (1 : ℂ[X]) = C 1 from rfl, roots_X_sub_C]
    rw [hroots, show Q.natDegree = 1 from natDegree_X_sub_C 1]
    simp [Finset.univ_unique]
  have hres := (sec2_resultant_eq_prod_eval hx hy).1
  have hQ_lc : (X - 1 : ℂ[X]).leadingCoeff = 1 := by
    rw [show (1 : ℂ[X]) = C 1 from rfl, leadingCoeff_X_sub_C]
  refine ⟨P, Q, (fun _ ↦ 0), (fun _ ↦ 1), rfl, rfl, natDegree_X, natDegree_X_sub_C 1, hx, hy,
    ?_, ?_, ?_, ?_⟩
  · rw [hres]
    simp [P, Q]
  · simp [P, Q]
  · simp [P, Q, hQ_lc]
  · simp [P, Q, hQ_lc]; norm_num

/-- Counterexample showing the discrepancy caused by the extra `B ^ (l - 1)` factor in the
general trinomial $q$-discriminant formula and its `(3, 2)` specialization: at `A = 1`, `B = 2`,
`q = 2`, the true $q$-discriminant is `-631` whereas both stated formulas evaluate to `-1262`. -/
theorem errata_ipt1_and_corr_counterexample :
    ∃ (A B q : ℂ),
      A = 1 ∧ B = 2 ∧ q = 2 ∧
      A ≠ 0 ∧ B ≠ 0 ∧ q ≠ 1 ∧
      (C A * X ^ 3 + C B * X ^ 2 + 1).natDegree = 3 ∧
      (C A * X ^ 3 + C B * X ^ 2 + 1).qDiscr q = -631 ∧
      (-1 : ℂ) ^ (3 * (3 + 1) / 2) *
        ((q ^ 3 - 1) ^ 3 * A ^ 2 - B ^ 3 * (1 - q ^ 2) ^ 2 * (q ^ 2 - q ^ 3) ^ (3 - 2)) *
        (A ^ (3 - 2 - 1) * B ^ (2 - 1) * (1 - q) ^ (-(3 : ℤ))) = -1262 ∧
      B * (A ^ 2 * (q ^ 3 - 1) ^ 3 + B ^ 3 * (q - 1) * q ^ 2 * (q ^ 2 - 1) ^ 2) /
          (1 - q) ^ 3 = -1262 ∧
      (C A * X ^ 3 + C B * X ^ 2 + 1).qDiscr q ≠
        B * (A ^ 2 * (q ^ 3 - 1) ^ 3 + B ^ 3 * (q - 1) * q ^ 2 * (q ^ 2 - 1) ^ 2) /
          (1 - q) ^ 3 := by
  refine ⟨1, 2, 2, rfl, rfl, rfl, one_ne_zero, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · refine le_antisymm ?_ (le_natDegree_of_ne_zero ?_)
    · compute_degree!
    · simp [coeff_X_pow, coeff_one]
  · rw [cor_corr_repaired 1 2 2 one_ne_zero (by norm_num)]
    norm_num
  · norm_num
  · norm_num
  · rw [cor_corr_repaired 1 2 2 one_ne_zero (by norm_num)]
    norm_num

/-- Counterexample showing both the spurious `B ^ 2` factor in the `(4, 3)` $q$-discriminant
expression and the opposite sign between `(q ^ 4 - 1) ^ 4 / ((q ^ 3 - 1) ^ 3 * (q ^ 3 - q ^ 4))`
and `ratio43 q` at `k = 4`, `l = 3`, `A = 1`, `B = 2`, `q = 2`. -/
theorem errata_case43_qdiscr_and_ratio_sign :
    ∃ (A B q : ℂ),
      A = 1 ∧ B = 2 ∧ q = 2 ∧
      A ≠ 0 ∧ B ≠ 0 ∧ q ≠ 1 ∧
      (C A * X ^ 4 + C B * X ^ 3 + 1).natDegree = 4 ∧
      (C A * X ^ 4 + C B * X ^ 3 + 1).qDiscr q = 6721 ∧
      B ^ 2 * (A ^ 3 * (q ^ 4 - 1) ^ 4 - B ^ 4 * (q - 1) * q ^ 3 * (q ^ 3 - 1) ^ 3) /
          (q - 1) ^ 4 = 26884 ∧
      (C A * X ^ 4 + C B * X ^ 3 + 1).qDiscr q ≠
        B ^ 2 * (A ^ 3 * (q ^ 4 - 1) ^ 4 - B ^ 4 * (q - 1) * q ^ 3 * (q ^ 3 - 1) ^ 3) /
          (q - 1) ^ 4 ∧
      (q ^ 4 - 1) ^ 4 / ((q ^ 3 - 1) ^ 3 * (q ^ 3 - q ^ 4)) = -50625 / 2744 ∧
      (1 + q + q ^ 2 + q ^ 3) ^ 4 / (q ^ 3 * (1 + q + q ^ 2) ^ 3) = 50625 / 2744 ∧
      ratio43 q = (1 + q + q ^ 2 + q ^ 3) ^ 4 / (q ^ 3 * (1 + q + q ^ 2) ^ 3) ∧
      (q ^ 4 - 1) ^ 4 / ((q ^ 3 - 1) ^ 3 * (q ^ 3 - q ^ 4)) ≠
        (1 + q + q ^ 2 + q ^ 3) ^ 4 / (q ^ 3 * (1 + q + q ^ 2) ^ 3) := by
  refine ⟨1, 2, 2, rfl, rfl, rfl, one_ne_zero, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · refine le_antisymm ?_ (le_natDegree_of_ne_zero ?_)
    · compute_degree!
    · simp [coeff_X_pow, coeff_one]
  · rw [thm_ipt1_repaired 1 2 2 (k := 4) (l := 3) (by decide) (by decide) (by decide)
      one_ne_zero (by norm_num)]
    norm_num
  · norm_num
  · rw [thm_ipt1_repaired 1 2 2 (k := 4) (l := 3) (by decide) (by decide) (by decide)
      one_ne_zero (by norm_num)]
    norm_num
  · norm_num
  · norm_num
  · exact ratio43_eq_poly_div (by norm_num)
  · norm_num

end QDiscrErrata

/-! ### 2. Frobenius Gaps (`P_n = 0` Identically) for `2 ≤ l < k` -/

section FrobeniusGapErrata

/-- Refutation of the unrestricted three-term zero-location statement (without `P_n ≠ 0`) for
every `2 ≤ l < k` at `n = 1`, proved directly via `exists_counterexample_at_one_of_two_le`. -/
theorem errata_shapiro_conjecture_unrestricted_false {k l : ℕ} (hl : 2 ≤ l) (hlk : l < k) :
    ¬ (∀ (A B : ℂ[X]) (n : ℕ) (z : ℂ),
        (threeTermRecSeq A B k l n).IsRoot z → A.eval z ≠ 0 → B.eval z ≠ 0 →
          (B.eval z ^ k / A.eval z ^ l).im = 0) := by
  intro h
  obtain ⟨A, B, z, hz, hAz, hBz, him⟩ := exists_counterexample_at_one_of_two_le hl hlk
  exact him (h A B 1 z hz hAz hBz)

/-- Refutation of the universally quantified coprime unrestricted three-term zero-location
statement across `1 ≤ l < k`. -/
theorem errata_shapiro_conjecture_coprime_unrestricted_false :
    ¬ (∀ k l : ℕ, 1 ≤ l → l < k → Nat.Coprime k l →
        ∀ (A B : ℂ[X]) (n : ℕ) (z : ℂ),
          (threeTermRecSeq A B k l n).IsRoot z → A.eval z ≠ 0 → B.eval z ≠ 0 →
            (B.eval z ^ k / A.eval z ^ l).im = 0) := by
  intro h
  exact errata_shapiro_conjecture_unrestricted_false (k := 3) (l := 2) (by decide) (by decide)
    (h 3 2 (by decide) (by decide) (by decide))

/-- Explicit `(3, 2)` witness at the Frobenius gap `n = 1` using nonconstant linear polynomials
`A = X + C 1` and `B = X + C (exp (I * π / 6))` at `z = 0`. -/
theorem errata_case32_n_one_counterexample :
    ∃ (A B : ℂ[X]) (z : ℂ),
      A = X + C 1 ∧ B = X + C (Complex.exp (Complex.I * Real.pi / 6)) ∧ z = 0 ∧
      A.natDegree = 1 ∧ B.natDegree = 1 ∧
      threeTermRecSeq A B 3 2 1 = 0 ∧
      (threeTermRecSeq A B 3 2 1).IsRoot z ∧
      A.eval z ≠ 0 ∧ B.eval z ≠ 0 ∧
      (B.eval z ^ 3 / A.eval z ^ 2).im = 1 ∧
      (B.eval z ^ 3 / A.eval z ^ 2).im ≠ 0 := by
  let ω : ℂ := Complex.exp (Complex.I * Real.pi / 6)
  have hω : ω ^ 3 = Complex.I := by
    dsimp only [ω]
    rw [← Complex.exp_nat_mul]
    have harg : ((3 : ℕ) : ℂ) * (Complex.I * Real.pi / 6) = Real.pi / 2 * Complex.I := by
      norm_num
      ring
    rw [harg, Complex.exp_pi_div_two_mul_I]
  refine ⟨X + C 1, X + C ω, 0, rfl, rfl, rfl, natDegree_X_add_C _, natDegree_X_add_C _, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · exact threeTermRecSeq_one_of_two_le_two_le _ _ (by decide) (by decide)
  · rw [IsRoot.def, threeTermRecSeq_one_of_two_le_two_le _ _ (by decide) (by decide), eval_zero]
  · simp
  · simp [ω, Complex.exp_ne_zero]
  · simp [hω]
  · simp [hω]

/-- Explicit `(4, 3)` witness across all three Frobenius gaps `n ∈ {1, 2, 5}` using nonconstant
linear polynomials `A = X + C 1` and `B = X + C (exp (I * π / 8))` at `z = 0`. -/
theorem errata_case43_frobenius_gap_counterexample :
    ∃ (A B : ℂ[X]) (z : ℂ),
      A = X + C 1 ∧ B = X + C (Complex.exp (Complex.I * Real.pi / 8)) ∧ z = 0 ∧
      A.natDegree = 1 ∧ B.natDegree = 1 ∧
      A.eval z ≠ 0 ∧ B.eval z ≠ 0 ∧
      (B.eval z ^ 4 / A.eval z ^ 3).im = 1 ∧
      (B.eval z ^ 4 / A.eval z ^ 3).im ≠ 0 ∧
      ∀ n ∈ ({1, 2, 5} : Set ℕ),
        threeTermRecSeq A B 4 3 n = 0 ∧ (threeTermRecSeq A B 4 3 n).IsRoot z := by
  let ω : ℂ := Complex.exp (Complex.I * Real.pi / 8)
  have hω : ω ^ 4 = Complex.I := by
    dsimp only [ω]
    rw [← Complex.exp_nat_mul]
    have harg : ((4 : ℕ) : ℂ) * (Complex.I * Real.pi / 8) = Real.pi / 2 * Complex.I := by
      norm_num
      ring
    rw [harg, Complex.exp_pi_div_two_mul_I]
  refine ⟨X + C 1, X + C ω, 0, rfl, rfl, rfl, natDegree_X_add_C _, natDegree_X_add_C _, ?_, ?_,
    ?_, ?_, ?_⟩
  · simp
  · simp [ω, Complex.exp_ne_zero]
  · simp [hω]
  · simp [hω]
  · intro n hn
    have hP1 : threeTermRecSeq (X + C 1) (X + C ω) 4 3 1 = 0 :=
      threeTermRecSeq_one_of_two_le_two_le _ _ (by decide) (by decide)
    have hP2 : threeTermRecSeq (X + C 1) (X + C ω) 4 3 2 = 0 :=
      threeTermRecSeq_of_pos_of_lt (by decide) (by decide) (by decide)
    have hP5 : threeTermRecSeq (X + C 1) (X + C ω) 4 3 5 = 0 := by
      rw [threeTermRecSeq_of_le (by decide) (by decide) (by decide) (by decide)]
      rw [show (5 - 3 : ℕ) = 2 by decide, show (5 - 4 : ℕ) = 1 by decide, hP2, hP1]
      ring
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
    rcases hn with rfl | rfl | rfl
    · exact ⟨hP1, by rw [IsRoot.def, hP1, eval_zero]⟩
    · exact ⟨hP2, by rw [IsRoot.def, hP2, eval_zero]⟩
    · exact ⟨hP5, by rw [IsRoot.def, hP5, eval_zero]⟩

end FrobeniusGapErrata

/-! ### 3. Missing Hypotheses (`ξ₂ ≠ ξ₃` and `n ≥ 3`) for `Gamma32` -/

section Gamma32Errata

private lemma neg_half_not_mem_Gamma32 : (-1 / 2 : ℂ) ∉ Gamma32 := by
  rw [mem_Gamma32_iff, mem_C1_iff_coords, mem_C2_iff_coords, mem_C3_iff]
  rintro (⟨hsq, _⟩ | ⟨hsq, _⟩ | ⟨_, him⟩)
  · norm_num at hsq
  · norm_num at hsq
  · have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    simp only [Complex.neg_im, Complex.div_ofNat_im, Complex.one_im, zero_div, neg_zero,
      abs_zero] at him
    linarith

/-- Counterexample showing necessity of the distinctness hypothesis `ξ₂ ≠ ξ₃`: for every
`n : ℕ` (in particular every `n ≥ 1`), `ξ₂ = ξ₃ = -1/2` satisfies `ξ₂ ≠ 0`, `ξ₃ ≠ 0`, `ξ₂ ≠ 1`,
`ξ₃ ≠ 1`, `ξ₂ + ξ₃ + 1 = 0`, and `(ξ₂ ^ (n + 1) - 1) / (ξ₂ - 1) = (ξ₃ ^ (n + 1) - 1) / (ξ₃ - 1)`,
yet `ξ₂ ∉ Gamma32`. -/
theorem errata_kab1_equal_roots_counterexample (n : ℕ) :
    ∃ (ξ₂ ξ₃ : ℂ),
      ξ₂ = -1 / 2 ∧ ξ₃ = -1 / 2 ∧
      ξ₂ ≠ 0 ∧ ξ₃ ≠ 0 ∧ ξ₂ ≠ 1 ∧ ξ₃ ≠ 1 ∧
      ξ₂ + ξ₃ + 1 = 0 ∧
      (ξ₂ ^ (n + 1) - 1) / (ξ₂ - 1) = (ξ₃ ^ (n + 1) - 1) / (ξ₃ - 1) ∧
      ξ₂ ∉ Gamma32 ∧ ξ₃ ∉ Gamma32 :=
  ⟨-1 / 2, -1 / 2, rfl, rfl, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, rfl, neg_half_not_mem_Gamma32, neg_half_not_mem_Gamma32⟩

/-- Direct refutation of the literal `∀ n ≥ 1` root-ratio membership claim when `ξ₂ ≠ ξ₃` is
omitted. -/
theorem errata_kab1_equal_roots_false :
    ¬ (∀ (n : ℕ), 1 ≤ n → ∀ (ξ₂ ξ₃ : ℂ),
        ξ₂ ≠ 0 → ξ₃ ≠ 0 → ξ₂ + ξ₃ + 1 = 0 →
        (ξ₂ ^ (n + 1) - 1) / (ξ₂ - 1) = (ξ₃ ^ (n + 1) - 1) / (ξ₃ - 1) →
        ξ₂ ∈ Gamma32 ∧ ξ₃ ∈ Gamma32) := fun h ↦
  neg_half_not_mem_Gamma32
    (h 1 le_rfl (-1 / 2) (-1 / 2) (by norm_num) (by norm_num) (by norm_num) rfl).1

/-- Counterexample showing necessity of the hypothesis `n ≥ 3` even when `ξ₂ ≠ ξ₃`: at `n = 2`,
`ξ₂ = 2` and `ξ₃ = -3` satisfy all algebraic hypotheses (both quotients equal `7`), yet neither
point lies on `Gamma32`. -/
theorem errata_kab1_n_two_counterexample :
    ∃ (ξ₂ ξ₃ : ℂ),
      ξ₂ = 2 ∧ ξ₃ = -3 ∧
      ξ₂ ≠ 0 ∧ ξ₃ ≠ 0 ∧ ξ₂ ≠ 1 ∧ ξ₃ ≠ 1 ∧ ξ₂ ≠ ξ₃ ∧
      ξ₂ + ξ₃ + 1 = 0 ∧
      (ξ₂ ^ (2 + 1) - 1) / (ξ₂ - 1) = 7 ∧
      (ξ₃ ^ (2 + 1) - 1) / (ξ₃ - 1) = 7 ∧
      (ξ₂ ^ (2 + 1) - 1) / (ξ₂ - 1) = (ξ₃ ^ (2 + 1) - 1) / (ξ₃ - 1) ∧
      ξ₂ ∉ Gamma32 ∧ ξ₃ ∉ Gamma32 := by
  refine ⟨2, -3, rfl, rfl, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · rw [mem_Gamma32_iff, mem_C1_iff_coords, mem_C2_iff_coords, mem_C3_iff]
    rintro (⟨hsq, _⟩ | ⟨hsq, _⟩ | ⟨hre, _⟩) <;> norm_num at *
  · rw [mem_Gamma32_iff, mem_C1_iff_coords, mem_C2_iff_coords, mem_C3_iff]
    rintro (⟨hsq, _⟩ | ⟨hsq, _⟩ | ⟨hre, _⟩) <;> norm_num at *

end Gamma32Errata

/-! ### 4. Upper Bound on `C4 ∪ C5` and `(4, 3)` Root-Ratio Counterexample at `n = 18` -/

section Gamma43Errata

private lemma ratio43_mem_C4 {q : ℂ} (hq : q ∈ C4) :
    (ratio43 q).im = 0 ∧ (ratio43 q).re ≤ 256 / 27 := by
  by_cases hq1 : q = 1
  · rw [hq1, ratio43_def]
    simp only [one_pow, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_mul, mul_zero, div_zero, Complex.zero_im, Complex.zero_re]
    norm_num
  have hnorm : ‖q‖ = 1 := (mem_C4_iff.mp hq).1
  obtain ⟨hsq, hre⟩ := mem_C4_iff_coords.mp hq
  have hq0 : q ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; exact one_ne_zero)
  let c : ℝ := q.re
  have hq_inv : q⁻¹ = star q := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hnorm]
    simp
  have hsum : q + q⁻¹ = ((2 * c : ℝ) : ℂ) := by
    rw [hq_inv]
    apply Complex.ext
    · simp [c]; ring
    · simp
  have hc_pos : 0 < 2 * c + 1 := by dsimp only [c] at *; linarith
  have hc_ne : (2 * (c : ℂ) + 1) ≠ 0 := by exact_mod_cast hc_pos.ne'
  have hnum_sq : (1 + q + q ^ 2 + q ^ 3) ^ 2 = q ^ 3 * (8 * (1 + (c : ℂ)) * (c : ℂ) ^ 2) := by
    have hid : (1 + q + q ^ 2 + q ^ 3) ^ 2 = q ^ 3 * ((q + q⁻¹ + 2) * (q + q⁻¹) ^ 2) := by
      field_simp [hq0]; ring
    rw [hid, hsum]; push_cast; ring
  have hnum : (1 + q + q ^ 2 + q ^ 3) ^ 4 = q ^ 6 * (64 * (1 + (c : ℂ)) ^ 2 * (c : ℂ) ^ 4) := by
    rw [show (1 + q + q ^ 2 + q ^ 3) ^ 4 = ((1 + q + q ^ 2 + q ^ 3) ^ 2) ^ 2 by ring, hnum_sq,
      mul_pow]
    ring
  have hden : q ^ 3 * (1 + q + q ^ 2) ^ 3 = q ^ 6 * (2 * (c : ℂ) + 1) ^ 3 := by
    have hid : 1 + q + q ^ 2 = q * (q + q⁻¹ + 1) := by field_simp [hq0]; ring
    rw [hid, mul_pow, hsum]; push_cast; ring
  have hratio : ratio43 q = ((64 * (1 + c) ^ 2 * c ^ 4 / (2 * c + 1) ^ 3 : ℝ) : ℂ) := by
    rw [ratio43_eq_poly_div hq1, hnum, hden]
    have hq6 : q ^ 6 ≠ 0 := pow_ne_zero 6 hq0
    push_cast
    field_simp [hq6, hc_ne]
  rw [hratio, Complex.ofReal_im, Complex.ofReal_re]
  refine ⟨rfl, ?_⟩
  have hc_le : c ≤ 1 := by
    have hcsq : c ^ 2 ≤ 1 := by dsimp only [c]; nlinarith [sq_nonneg q.im]
    nlinarith
  have hpoly : 4 * (2 * c + 1) ^ 3 - 27 * (1 + c) ^ 2 * c ^ 4 =
      (1 - c) * (3 * c + 1) * (3 * c ^ 2 + 4 * c + 2) ^ 2 := by ring
  have hpoly_nonneg : 0 ≤ 4 * (2 * c + 1) ^ 3 - 27 * (1 + c) ^ 2 * c ^ 4 := by
    rw [hpoly]
    have h1 : 0 ≤ 1 - c := by linarith
    have h2 : 0 ≤ 3 * c + 1 := by dsimp only [c] at *; linarith
    have h3 : 0 ≤ (3 * c ^ 2 + 4 * c + 2) ^ 2 := sq_nonneg _
    positivity
  rw [div_le_div_iff₀ (pow_pos hc_pos 3) (by norm_num)]
  linarith

private lemma ratio43_mem_C5 {q : ℂ} (hq : q ∈ C5) :
    (ratio43 q).im = 0 ∧ (ratio43 q).re ≤ 256 / 27 := by
  have hc5_real := mem_C5_iff.mp hq
  by_cases hqm1 : q = -1
  · rw [hqm1, ratio43_def]; norm_num
  have h1q : 1 + q ≠ 0 := fun h ↦ hqm1 (by linear_combination h)
  have hq0 : q ≠ 0 := fun h0 ↦ by
    rw [h0, Complex.zero_re, Complex.zero_im] at hc5_real
    norm_num at hc5_real
  have hq1 : q ≠ 1 := fun h1 ↦ by
    rw [h1, Complex.one_re, Complex.one_im] at hc5_real
    norm_num at hc5_real
  let s : ℂ := star q
  have hs0 : s ≠ 0 := by simpa [s] using hq0
  have hstar_1q : 1 + s = star (1 + q) := by simp [s]
  have h1s : 1 + s ≠ 0 := by rw [hstar_1q, ne_eq, star_eq_zero]; exact h1q
  let c5 : ℂ := 1 + q + s + q ^ 2 + s ^ 2 + q ^ 2 * s + q * s ^ 2 + q ^ 2 * s ^ 2
  have hc5 : c5 = 0 := by
    have hc5_eq : c5 =
        ((1 + 2 * q.re + 2 * q.re ^ 2 + 2 * q.re ^ 3 + q.re ^ 4 -
          2 * q.im ^ 2 + 2 * q.re * q.im ^ 2 + 2 * q.re ^ 2 * q.im ^ 2 + q.im ^ 4 : ℝ) : ℂ) := by
      push_cast
      apply Complex.ext
      · simp [c5, s, pow_succ]; ring
      · simp [c5, s, pow_succ]; ring
    rw [hc5_eq, hc5_real, Complex.ofReal_zero]
  let u : ℂ := -(q * (1 + s)) / (s * (1 + q))
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_div, norm_neg, norm_mul, norm_mul, show ‖s‖ = ‖q‖ by simp [s], hstar_1q, norm_star]
    have hnq : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq0
    have hn1q : ‖1 + q‖ ≠ 0 := norm_ne_zero_iff.mpr h1q
    field_simp [hnq, hn1q]
  have hu_re : -1 / 3 ≤ u.re := by
    have hstar_u : star u = -(s * (1 + q)) / (q * (1 + s)) := by simp [u, s]
    have hsum_u : u + star u = ((2 * u.re : ℝ) : ℂ) := by
      apply Complex.ext
      · simp; ring
      · simp
    let c5_4 : ℂ := 4 * c5
    let num_re : ℂ :=
      2 * q * s * (1 + q) * (1 + s) - 3 * (q ^ 2 * (1 + s) ^ 2 + s ^ 2 * (1 + q) ^ 2)
    have hid_re : c5_4 + num_re = (q + s + 2) ^ 2 := by dsimp only [c5_4, c5, num_re]; ring
    have hnum_eq : num_re = (((2 * q.re + 2) ^ 2 : ℝ) : ℂ) := by
      have hc5_4 : c5_4 = 0 := by simp [c5_4, hc5]
      rw [hc5_4, zero_add] at hid_re
      have hqs : q + s + 2 = ((2 * q.re + 2 : ℝ) : ℂ) := by
        apply Complex.ext
        · simp [s]; ring
        · simp [s]
      rw [hid_re, hqs, ← Complex.ofReal_pow]
    have hden_eq : q * s * (1 + q) * (1 + s) =
        ((Complex.normSq q * Complex.normSq (1 + q) : ℝ) : ℂ) := by
      have hqns : q * s = (Complex.normSq q : ℂ) := by simpa [s] using Complex.mul_conj q
      have h1ns : (1 + q) * (1 + s) = (Complex.normSq (1 + q) : ℂ) := by
        rw [hstar_1q]; simpa using Complex.mul_conj (1 + q)
      rw [mul_assoc (q * s) (1 + q) (1 + s), hqns, h1ns, ← Complex.ofReal_mul]
    have h3u : 3 * (u + star u) + 2 = num_re / (q * s * (1 + q) * (1 + s)) := by
      rw [hstar_u]; dsimp only [u, num_re]; field_simp [hq0, hs0, h1q, h1s]; ring
    rw [hsum_u, hnum_eq, hden_eq, ← Complex.ofReal_div] at h3u
    have h3u_lhs : 3 * ((2 * u.re : ℝ) : ℂ) + 2 = ((3 * (2 * u.re) + 2 : ℝ) : ℂ) := by
      push_cast; rfl
    have hre_eq : 3 * (2 * u.re) + 2 =
        (2 * q.re + 2) ^ 2 / (Complex.normSq q * Complex.normSq (1 + q)) :=
      Complex.ofReal_injective (h3u_lhs.symm.trans h3u)
    have hden_pos : 0 < Complex.normSq q * Complex.normSq (1 + q) :=
      mul_pos (Complex.normSq_pos.mpr hq0) (Complex.normSq_pos.mpr h1q)
    have hnonneg : 0 ≤ 3 * (2 * u.re) + 2 := by
      rw [hre_eq]; exact div_nonneg (sq_nonneg _) hden_pos.le
    linarith
  have hu_C4 : u ∈ C4 := mem_C4_iff.mpr ⟨hu_norm, hu_re⟩
  have hrel : (u ^ 2 + u + 1) * q ^ 2 + u * (u + 1) * q + u ^ 2 = 0 := by
    have hid : (u ^ 2 + u + 1) * q ^ 2 + u * (u + 1) * q + u ^ 2 =
        q ^ 2 * c5 / (s ^ 2 * (1 + q) ^ 2) := by
      dsimp only [u, c5]; field_simp [hs0, h1q]; ring
    rw [hid, hc5, mul_zero, zero_div]
  by_cases hu1 : u = 1
  · rw [hu1] at hrel
    have hquad : 3 * q ^ 2 + 2 * q + 1 = 0 := by linear_combination hrel
    have hq3_eq : 9 * q ^ 3 = q + 2 := by linear_combination (3 * q - 2) * hquad
    have hq2_eq : 3 * (1 + q + q ^ 2) = q + 2 := by linear_combination hquad
    have hq4_eq : 9 * (1 + q + q ^ 2 + q ^ 3) = 4 * (q + 2) := by
      linear_combination (3 * q + 1) * hquad
    have hq2_ne : q + 2 ≠ 0 := fun h0 ↦ by
      rw [h0] at hq3_eq
      exact (mul_ne_zero (by norm_num) (pow_ne_zero 3 hq0)) hq3_eq
    have hratio10 : ratio43 q = (256 / 27 : ℂ) := by
      rw [ratio43_eq_poly_div hq1]
      have h123 : 1 + q + q ^ 2 + q ^ 3 = 4 / 9 * (q + 2) := by linear_combination hq4_eq / 9
      have h12 : 1 + q + q ^ 2 = 1 / 3 * (q + 2) := by linear_combination hq2_eq / 3
      have hq3' : q ^ 3 = 1 / 9 * (q + 2) := by linear_combination hq3_eq / 9
      rw [h123, h12, hq3']; field_simp [hq2_ne]; ring
    rw [hratio10]; norm_num
  · have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm]; exact one_ne_zero)
    have h1u_ne : 1 + u + u ^ 2 ≠ 0 := by
      have hu_inv : u⁻¹ = star u := by
        rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hu_norm]; simp
      have hsum_u : u + u⁻¹ = ((2 * u.re : ℝ) : ℂ) := by
        rw [hu_inv]; apply Complex.ext
        · simp; ring
        · simp
      have hid : 1 + u + u ^ 2 = u * (u + u⁻¹ + 1) := by field_simp [hu0]; ring
      rw [hid, hsum_u]
      exact mul_ne_zero hu0 (by exact_mod_cast (by linarith : 2 * u.re + 1 ≠ 0))
    have hcub : q ^ 3 * (1 + u + u ^ 2) = u ^ 3 * (1 + q + q ^ 2) := by
      linear_combination (q - u) * hrel
    have h1q_ne : 1 + q + q ^ 2 ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at hcub; exact mul_ne_zero (pow_ne_zero 3 hq0) h1u_ne hcub
    let R : ℂ := (1 + q + q ^ 2) / q ^ 3
    have hR0 : R ≠ 0 := div_ne_zero h1q_ne (pow_ne_zero 3 hq0)
    have hR_u : R = (1 + u + u ^ 2) / u ^ 3 := by
      dsimp only [R]; rw [div_eq_div_iff (pow_ne_zero 3 hq0) (pow_ne_zero 3 hu0)]
      linear_combination -hcub
    have hq_12 : 1 + q + q ^ 2 = q ^ 3 * R := by dsimp only [R]; field_simp [pow_ne_zero 3 hq0]
    have hq_123 : 1 + q + q ^ 2 + q ^ 3 = q ^ 3 * (1 + R) := by linear_combination hq_12
    have hu_12 : 1 + u + u ^ 2 = u ^ 3 * R := by rw [hR_u]; field_simp [pow_ne_zero 3 hu0]
    have hu_123 : 1 + u + u ^ 2 + u ^ 3 = u ^ 3 * (1 + R) := by linear_combination hu_12
    have hratio_eq : ratio43 q = ratio43 u := by
      rw [ratio43_eq_poly_div hq1, ratio43_eq_poly_div hu1, hq_123, hq_12, hu_123, hu_12]
      have h1 : (q ^ 3 * (1 + R)) ^ 4 / (q ^ 3 * (q ^ 3 * R) ^ 3) = (1 + R) ^ 4 / R ^ 3 := by
        field_simp [pow_ne_zero 3 hq0, pow_ne_zero 3 hR0]
      have h2 : (u ^ 3 * (1 + R)) ^ 4 / (u ^ 3 * (u ^ 3 * R) ^ 3) = (1 + R) ^ 4 / R ^ 3 := by
        field_simp [pow_ne_zero 3 hu0, pow_ne_zero 3 hR0]
      rw [h1, h2]
    rw [hratio_eq]
    exact ratio43_mem_C4 hu_C4

/-- On the curve `C4 ∪ C5`, the rational map `ratio43` takes real values bounded above by
`256 / 27`. -/
theorem ratio43_re_le_256_div_27_of_mem_C4_or_C5 {q : ℂ} (hq : q ∈ C4 ∪ C5) :
    (ratio43 q).im = 0 ∧ (ratio43 q).re ≤ 256 / 27 := by
  rcases hq with h4 | h5
  · exact ratio43_mem_C4 h4
  · exact ratio43_mem_C5 h5

private lemma threeTermRecSeq_one_X_four_three_18 :
    threeTermRecSeq (1 : ℂ[X]) X 4 3 18 = X ^ 2 * (X ^ 4 - C 10) := by
  refine Polynomial.funext fun w ↦ ?_
  rw [threeTermRecSeq_eval, eval_one, eval_X,
    threeTermRecSeq_one_four_three_eq w (by decide : 18 ≠ 1 ∧ 18 ≠ 2 ∧ 18 ≠ 5)]
  have hc52 : Nat.choose 5 2 = 10 := by decide
  have hc66 : Nat.choose 6 6 = 1 := by decide
  have hH18 : H43 18 = X - C (10 : ℝ) := by
    rw [H43_def]
    simp only [show 18 / 3 - (18 + 3) / 4 + 1 = 2 by decide, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add]
    rw [show (18 + 3) / 4 = 5 by decide, show (3 * 18) % 4 = 2 by decide, hc52, hc66]
    norm_num
    ring
  rw [hH18]
  simp [show (3 * 18) % 4 = 2 by decide]

/-- Counterexample showing that a root `z₀` of a nonzero `(4, 3)` polynomial `P_n` can have
`B(z₀) ^ 4 / A(z₀) ^ 3 > 256 / 27`, forcing all pairwise quotients of the four distinct roots of
`D(t, z₀)` to lie outside `C4 ∪ C5`: at `n = 18`, `A = 1`, `B = X`, `z₀ = 10 ^ (1 / 4)`, we have
`P_18(z₀) = 0`, `B(z₀) ^ 4 / A(z₀) ^ 3 = 10`, `discr D = -14 ≠ 0`, and `t_i / t_j ∉ C4 ∪ C5`
for every `i ≠ j`. -/
theorem errata_kab_n18_counterexample :
    ∃ (A B : ℂ[X]) (n : ℕ) (z₀ : ℂ),
      n = 18 ∧ A = 1 ∧ B = X ∧ z₀ = (((10 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) ∧
      threeTermRecSeq A B 4 3 n ≠ 0 ∧
      (threeTermRecSeq A B 4 3 n).IsRoot z₀ ∧
      A.eval z₀ ≠ 0 ∧ B.eval z₀ ≠ 0 ∧
      B.eval z₀ ^ 4 / A.eval z₀ ^ 3 = 10 ∧
      (C (A.eval z₀) * X ^ 4 + C (B.eval z₀) * X ^ 3 + 1).discr = -14 ∧
      ∃ (t : Fin 4 → ℂ),
        IsRootEnumeration (C (A.eval z₀) * X ^ 4 + C (B.eval z₀) * X ^ 3 + 1) t ∧
        Function.Injective t ∧ (∀ i : Fin 4, t i ≠ 0) ∧
        ∀ i j : Fin 4, i ≠ j → t i / t j ∉ C4 ∧ t i / t j ∉ C5 := by
  let z₀ : ℂ := (((10 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ)
  have hz₀_pow4_real : ((10 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = 10 := by
    rw [← Real.rpow_natCast ((10 : ℝ) ^ (1 / 4 : ℝ)) 4,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
    norm_num
  have hz₀_pow4 : z₀ ^ 4 = 10 := by
    dsimp only [z₀]
    exact_mod_cast hz₀_pow4_real
  have hz₀_ne : z₀ ≠ 0 := by
    intro h0; rw [h0, zero_pow (by decide)] at hz₀_pow4; norm_num at hz₀_pow4
  have hP18_ne : threeTermRecSeq (1 : ℂ[X]) X 4 3 18 ≠ 0 := by
    rw [threeTermRecSeq_one_X_four_three_18]
    intro h0; have h1 := congrArg (Polynomial.eval 1) h0; norm_num at h1
  have hP18_root : (threeTermRecSeq (1 : ℂ[X]) X 4 3 18).IsRoot z₀ := by
    rw [IsRoot.def, threeTermRecSeq_one_X_four_three_18]; simp [hz₀_pow4]
  let D : ℂ[X] := C ((1 : ℂ[X]).eval z₀) * X ^ 4 + C (X.eval z₀) * X ^ 3 + 1
  have hD_eq : D = C (1 : ℂ) * X ^ 4 + C z₀ * X ^ 3 + 1 := by simp [D, z₀]
  have hD_deg : D.natDegree = 4 := by
    rw [hD_eq]
    refine le_antisymm ?_ (le_natDegree_of_ne_zero ?_)
    · compute_degree!
    · simp [coeff_X_pow, coeff_one]
  have hD_discr : D.discr = -14 := by
    rw [hD_eq, ← qDiscr_one, qDiscr_trinomial_four_three 1 1 z₀ one_ne_zero]
    simp only [QAnalogue.qInt_one_left, one_pow, mul_one, hz₀_pow4]; norm_num
  have hD_ne : D ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hD_deg; norm_num at hD_deg
  have hD_sep : D.Separable := (Polynomial.discr_ne_zero_iff hD_ne).mp (by rw [hD_discr]; norm_num)
  have hD_splits : (D.map (algebraMap ℂ ℂ)).Splits := IsAlgClosed.splits _
  obtain ⟨t', ht'⟩ := (exists_isRootEnumeration_iff_splits (ι := Fin D.natDegree) (L := ℂ)
    (by simp)).mpr hD_splits
  let e : Fin 4 ≃ Fin D.natDegree := finCongr hD_deg.symm
  let t : Fin 4 → ℂ := t' ∘ e
  have ht : IsRootEnumeration D t := (isRootEnumeration_comp_equiv_iff e).mpr ht'
  have ht_inj : Function.Injective t :=
    ((ht'.injective_iff_separable (by simp) hD_ne).mpr hD_sep).comp e.injective
  have ht_ne0 : ∀ i : Fin 4, t i ≠ 0 := by
    intro i hi
    have hroot : t i ∈ D.rootSet ℂ := by rw [← ht.range_eq_rootSet]; exact ⟨i, rfl⟩
    have hev : D.eval (t i) = 0 := by simpa using (mem_rootSet.mp hroot).2
    rw [hi, hD_eq] at hev; simp at hev
  refine ⟨1, X, 18, z₀, rfl, rfl, rfl, rfl, hP18_ne, hP18_root, by simp, by simp [hz₀_ne],
    by simp [hz₀_pow4], hD_discr, t, ht, ht_inj, ht_ne0, ?_⟩
  intro i j hij
  let q : ℂ := t i / t j
  have hq1 : q ≠ 1 := fun h1 ↦ hij (ht_inj ((div_eq_one_iff_eq (ht_ne0 j)).mp h1))
  have hti : t' (e i) = algebraMap ℂ ℂ q * t' (e j) := by
    simp only [Algebra.algebraMap_self, RingHom.id_apply, q]
    exact (div_mul_cancel₀ (t i) (ht_ne0 j)).symm
  have hqdiscr0 : D.qDiscr q = 0 :=
    (qDiscr_eq_zero_iff_exists_root_ratio' q hD_ne ht').mpr ⟨e i, e j, e.injective.ne hij, hti⟩
  rw [hD_eq] at hqdiscr0
  have hipt := thm_ipt1_repaired (1 : ℂ) z₀ q (k := 4) (l := 3) (by decide) (by decide)
    (by decide) one_ne_zero hq1
  rw [hqdiscr0] at hipt
  have h1q4 : (1 - q) ^ 4 ≠ 0 := pow_ne_zero 4 (sub_ne_zero.mpr hq1.symm)
  have hpoly_zero : (q ^ 4 - 1) ^ 4 - 10 * (1 - q ^ 3) ^ 3 * (q ^ 3 - q ^ 4) = 0 := by
    have h1 : (-1 : ℂ) ^ (4 * (4 + 1) / 2) = 1 := by norm_num
    have h2 : (1 : ℂ) ^ (4 - 3 - 1) = 1 := by norm_num
    have h3 : (1 : ℂ) ^ 3 = 1 := one_pow 3
    rw [h1, h2, h3, one_mul, mul_one, hz₀_pow4, show (4 - 3 : ℕ) = 1 by decide, pow_one] at hipt
    field_simp [h1q4] at hipt
    linear_combination -hipt
  have hq0 : q ≠ 0 := div_ne_zero (ht_ne0 i) (ht_ne0 j)
  have hq3_ne1 : q ^ 3 - 1 ≠ 0 := by
    intro hq3
    have hq3_eq1 : q ^ 3 = 1 := sub_eq_zero.mp hq3
    rw [show 1 - q ^ 3 = 0 by linear_combination -hq3] at hpoly_zero
    have hq4_eq1 : q ^ 4 = 1 := by
      have hp4 : (q ^ 4 - 1) ^ 4 = 0 := by linear_combination hpoly_zero
      exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hp4)
    have hq_eq1 : q = 1 := by
      calc q = q ^ 4 * (q ^ 3)⁻¹ := by field_simp [hq0]
        _ = 1 := by rw [hq4_eq1, hq3_eq1]; norm_num
    exact hq1 hq_eq1
  have hden_ne : (q - 1) * q ^ 3 * (q ^ 3 - 1) ^ 3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hq1) (pow_ne_zero 3 hq0)) (pow_ne_zero 3 hq3_ne1)
  have hratio_eq : ratio43 q = 10 := by
    rw [ratio43_def, div_eq_iff hden_ne]; linear_combination hpoly_zero
  have not_mem_of_ratio : ∀ h : q ∈ C4 ∪ C5, False := fun h ↦ by
    have hle := (ratio43_re_le_256_div_27_of_mem_C4_or_C5 h).2
    rw [hratio_eq] at hle; norm_num at hle
  exact ⟨fun h4 ↦ not_mem_of_ratio (Or.inl h4), fun h5 ↦ not_mem_of_ratio (Or.inr h5)⟩

end Gamma43Errata

end Papers.arxiv_1910_00278

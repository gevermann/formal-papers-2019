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
public import Papers.arxiv_1910_00278.Case43Bounds

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Section 4 `(4, 3)` Case: Theorem 10, Range on `Omega43`, and Repaired Lemma 9

This module completes Section 4 of Innocent Ndikubwayo's *Around a Conjecture of K. Tran*
(`arXiv:1910.00278v1`) for the recurrence `P_n(z) + B(z) P_{n-3}(z) + A(z) P_{n-4}(z) = 0`,
proved under standard Lean axioms using the IVT root-counting theorems of
`Papers.arxiv_1910_00278.Case43Bounds`:

1. **Theorem 10 (`(4, 3)` Main Theorem)**:
   - `H43_real_root_pos`, `thm_43_of_ne`, `thm_43`, `ndikubwayoSignConjectureAt_four_three`, and
     `shapiroThreeTermConjectureAt_four_three`.
2. **Range and modulus inequalities for `ratio43` and `trig43`**:
   - `trig43_mem_Icc_of_neg_one_third_le`, `ratio43_im_eq_zero_of_mem_C4`,
     `ratio43_im_eq_zero_of_mem_C5`, `trig43_two_mul_sub_eq`,
     `trig43_nonneg_of_mem_Omega43_angles`, `trig43_image_Ico_left`, `trig43_image_Ioc_right`,
     `ratio43_image_Omega43`, `case43_modulus_ge_one_iff_cos`, and `case43_angle_ineq_iff`.
3. **Repaired Lemma 9**:
   - `lemma_kab_vieta`, `lemma_kab_C4_to_C5`, `lemma_kab_C5_to_C4`,
     `lemma_kab_repaired_of_ratio`, and `lemma_kab_repaired`.

## Main declarations

- `H43_real_root_pos`, `thm_43_of_ne`, `thm_43`, `ndikubwayoSignConjectureAt_four_three`,
  `shapiroThreeTermConjectureAt_four_three`
- `trig43_mem_Icc_of_neg_one_third_le`, `ratio43_im_eq_zero_of_mem_C4`,
  `ratio43_im_eq_zero_of_mem_C5`, `trig43_two_mul_sub_eq`, `trig43_nonneg_of_mem_Omega43_angles`,
  `trig43_image_Ico_left`, `trig43_image_Ioc_right`, `ratio43_image_Omega43`,
  `case43_modulus_ge_one_iff_cos`, `case43_angle_ineq_iff`
- `lemma_kab_vieta`, `lemma_kab_C4_to_C5`, `lemma_kab_C5_to_C4`, `lemma_kab_repaired_of_ratio`,
  `lemma_kab_repaired`

## Source correspondence

- `After_Review-6-clean.tex` (`arXiv:1910.00278v1`), Section 4:
  - Theorem 10, range of `f` on `Ω`, and modulus inequality (Equations (4.16)–(4.17)):
    `thm_43_of_ne`, `thm_43`, `ndikubwayoSignConjectureAt_four_three`,
    `shapiroThreeTermConjectureAt_four_three`, `ratio43_im_eq_zero_of_mem_C4`,
    `ratio43_im_eq_zero_of_mem_C5`, `ratio43_image_Omega43`, `case43_modulus_ge_one_iff_cos`,
    `case43_angle_ineq_iff`.
  - Lemma 9 (repaired): `lemma_kab_vieta`, `lemma_kab_C4_to_C5`,
    `lemma_kab_C5_to_C4`, `lemma_kab_repaired_of_ratio`, `lemma_kab_repaired`.

## Formalization notes

- Lemma 9 in `arXiv:1910.00278v1` omits the threshold condition
  `(B(z₀)^4 / A(z₀)^3).re ≤ 256 / 27`: when `(B(z₀)^4 / A(z₀)^3).re > 256 / 27`, two roots
  leave `C4` and produce real quotients outside `C4 ∪ C5` (see `README.md` and `Errata.lean`).
- In Equations (4.16)–(4.17), the algebraic equivalence with `(2 cos θ + 1) cos θ ≤ 0`
  excludes `u = -1` (`cos θ = -1`, which would force `B(z₀) = 0`) and `u^2 + u + 1 = 0`.
-/

public section

namespace Papers.arxiv_1910_00278

open Polynomial

/-! ### Section 1: The `(4, 3)` Main Theorem and Conjectures -/

section Main43

/-- Every real root of `H43 n` (`n ≠ 1, 2, 5`) is strictly positive. -/
theorem H43_real_root_pos {n : ℕ} (hn : n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 5) {r : ℝ}
    (hr : (H43 n).IsRoot r) : 0 < r := by
  have hc : ((H43 n).map Complex.ofRealHom).IsRoot (r : ℂ) := by
    rw [IsRoot.def, ← Complex.ofRealHom_eq_coe, eval_map_apply, hr.eq_zero, map_zero]
  obtain ⟨r', hr', heq, _⟩ := H43_complex_root_mem_Ioi hn hc
  exact Complex.ofReal_injective heq ▸ hr'

/-- **`(k, l) = (4, 3)` Main Theorem (`n ∉ {1, 2, 5}` form)**: every zero `z` of `P_n`
(`n ≠ 1, 2, 5`) with `A(z) ≠ 0` and `B(z) ≠ 0` satisfies `(B(z)^4 / A(z)^3).im = 0` and
`0 ≤ (B(z)^4 / A(z)^3).re`. -/
theorem thm_43_of_ne {A B : ℂ[X]} {n : ℕ} {z : ℂ} (hn : n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 5)
    (hz : (threeTermRecSeq A B 4 3 n).IsRoot z) (hAz : A.eval z ≠ 0) (hBz : B.eval z ≠ 0) :
    (B.eval z ^ 4 / A.eval z ^ 3).im = 0 ∧ 0 ≤ (B.eval z ^ 4 / A.eval z ^ 3).re := by
  obtain ⟨ζ, hζ4⟩ := IsAlgClosed.exists_pow_nat_eq (A.eval z) (by norm_num : 0 < 4)
  have hζ0 : ζ ≠ 0 := fun h0 ↦ hAz (by rw [h0, zero_pow (by norm_num)] at hζ4; exact hζ4.symm)
  let w : ℂ := B.eval z / ζ ^ 3
  have hw0 : w ≠ 0 := div_ne_zero hBz (pow_ne_zero 3 hζ0)
  have hsc := threeTermRecSeq_const_scale (B := B.eval z) hζ0 hζ4 3 n
  rw [show threeTermRecSeq (A.eval z) (B.eval z) 4 3 n = 0 by simpa [IsRoot.def] using hz]
    at hsc
  have hP1 : threeTermRecSeq (1 : ℂ) w 4 3 n = 0 :=
    (mul_eq_zero.mp hsc.symm).resolve_left (pow_ne_zero n hζ0)
  rw [threeTermRecSeq_one_four_three_eq w hn] at hP1
  have hroot : ((H43 n).map Complex.ofRealHom).IsRoot (w ^ 4) :=
    (mul_eq_zero.mp hP1).resolve_left (pow_ne_zero ((3 * n) % 4) hw0)
  obtain ⟨r, hr_pos, hr_eq, _⟩ := H43_complex_root_mem_Ioi hn hroot
  have hratio : B.eval z ^ 4 / A.eval z ^ 3 = (r : ℂ) := by
    calc B.eval z ^ 4 / A.eval z ^ 3 = (B.eval z / ζ ^ 3) ^ 4 := by
          rw [div_pow, ← pow_mul, show 3 * 4 = 4 * 3 by rfl, pow_mul, hζ4]
      _ = (r : ℂ) := hr_eq
  rw [hratio, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, hr_pos.le⟩

/-- **`(k, l) = (4, 3)` Main Theorem (`P_n ≠ 0` form)**: every zero `z` of a nonzero polynomial
`threeTermRecSeq A B 4 3 n` satisfying `A(z) ≠ 0` and `B(z) ≠ 0` lies on `(B^4 / A^3).im = 0`
with `0 ≤ (B^4 / A^3).re`. -/
theorem thm_43 {A B : ℂ[X]} {n : ℕ} {z : ℂ} (hP : threeTermRecSeq A B 4 3 n ≠ 0)
    (hz : (threeTermRecSeq A B 4 3 n).IsRoot z) (hAz : A.eval z ≠ 0) (hBz : B.eval z ≠ 0) :
    (B.eval z ^ 4 / A.eval z ^ 3).im = 0 ∧ 0 ≤ (B.eval z ^ 4 / A.eval z ^ 3).re := by
  have hn1 : n ≠ 1 := fun h ↦
    hP (by subst h; exact threeTermRecSeq_one_of_two_le_two_le A B (by decide) (by decide))
  have hn2 : n ≠ 2 := fun h ↦
    hP (by subst h; exact threeTermRecSeq_of_pos_of_lt (by decide) (by decide) (by decide))
  have hn5 : n ≠ 5 := by
    intro h; subst h; apply hP
    rw [threeTermRecSeq_of_le (by decide) (by decide) (by decide) (by decide),
      show (5 - 3 : ℕ) = 2 by decide, show (5 - 4 : ℕ) = 1 by decide,
      threeTermRecSeq_one_of_two_le_two_le A B (by decide) (by decide),
      threeTermRecSeq_of_pos_of_lt (by decide) (by decide) (by decide)]
    ring
  exact thm_43_of_ne ⟨hn1, hn2, hn5⟩ hz hAz hBz

/-- Ndikubwayo's sign conjecture holds unconditionally at `(k, l) = (4, 3)`. -/
theorem ndikubwayoSignConjectureAt_four_three : NdikubwayoSignConjectureAt 4 3 := by
  rw [ndikubwayoSignConjectureAt_iff_cases]
  intro A B n z hP hz hAz hBz
  obtain ⟨him, hre⟩ := thm_43 hP hz hAz hBz
  refine ⟨him, fun _ ↦ hre, fun h4 ↦ absurd h4 (by decide), fun h4 ↦ absurd h4 (by decide)⟩

/-- Shapiro's three-term conjecture holds unconditionally at `(k, l) = (4, 3)`. -/
theorem shapiroThreeTermConjectureAt_four_three : ShapiroThreeTermConjectureAt 4 3 :=
  ndikubwayoSignConjectureAt_four_three.shapiroThreeTermConjectureAt

end Main43

/-! ### Section 2: Algebraic Characterizations and Repaired Root-Ratio Lemma -/

section LemmaKab

/-- Along `-1 / 3 ≤ Real.cos θ` with `Real.cos θ ≠ 1`, `trig43 θ ∈ [0, 256 / 27]`. -/
theorem trig43_mem_Icc_of_neg_one_third_le {θ : ℝ} (hc1 : -1 / 3 ≤ Real.cos θ)
    (hc2 : Real.cos θ ≠ 1) :
    0 ≤ trig43 θ ∧ trig43 θ ≤ 256 / 27 := by
  rw [trig43_eq θ hc2]
  set c : ℝ := Real.cos θ
  have hc_pos : 0 < 2 * c + 1 := by linarith
  have hc_le : c ≤ 1 := Real.cos_le_one θ
  refine ⟨div_nonneg (by positivity) (pow_pos hc_pos 3).le, ?_⟩
  rw [div_le_iff₀ (pow_pos hc_pos 3)]
  have hid : 256 / 27 * (2 * c + 1) ^ 3 - 64 * (1 + c) ^ 2 * c ^ 4 =
      64 / 27 * (1 - c) * (3 * c + 1) * (3 * c ^ 2 + 4 * c + 2) ^ 2 := by ring
  have h1 : 0 ≤ 1 - c := by linarith
  have h2 : 0 ≤ 3 * c + 1 := by linarith
  have hnn : 0 ≤ 64 / 27 * (1 - c) * (3 * c + 1) * (3 * c ^ 2 + 4 * c + 2) ^ 2 := by positivity
  linarith

/-- Every point `q ∈ C4` satisfies `(ratio43 q).im = 0` and `0 ≤ (ratio43 q).re ≤ 256 / 27`. -/
theorem ratio43_im_eq_zero_of_mem_C4 {q : ℂ} (hq : q ∈ C4) :
    (ratio43 q).im = 0 ∧ 0 ≤ (ratio43 q).re ∧ (ratio43 q).re ≤ 256 / 27 := by
  by_cases hq1 : q = 1
  · rw [hq1, ratio43_def]; norm_num
  have hnorm : ‖q‖ = 1 := (mem_C4_iff.mp hq).1
  have hre : -1 / 3 ≤ q.re := (mem_C4_iff.mp hq).2
  have hq0 : q ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; exact one_ne_zero)
  let c : ℝ := q.re
  have hq_inv : q⁻¹ = star q := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hnorm]; simp
  have hsum : q + q⁻¹ = ((2 * c : ℝ) : ℂ) := by
    rw [hq_inv]
    apply Complex.ext
    · simp [c]; ring
    · simp
  have hc_pos : 0 < 2 * c + 1 := by dsimp [c] at *; linarith
  have hc_ne : (2 * (c : ℂ) + 1) ≠ 0 := by exact_mod_cast hc_pos.ne'
  have hnum : (1 + q + q ^ 2 + q ^ 3) ^ 4 = q ^ 6 * (64 * (1 + (c : ℂ)) ^ 2 * (c : ℂ) ^ 4) := by
    have hsq : (1 + q + q ^ 2 + q ^ 3) ^ 2 = q ^ 3 * ((q + q⁻¹ + 2) * (q + q⁻¹) ^ 2) := by
      field_simp [hq0]; ring
    rw [show (1 + q + q ^ 2 + q ^ 3) ^ 4 = ((1 + q + q ^ 2 + q ^ 3) ^ 2) ^ 2 by ring, hsq, hsum,
      mul_pow]
    push_cast; ring
  have hden : q ^ 3 * (1 + q + q ^ 2) ^ 3 = q ^ 6 * (2 * (c : ℂ) + 1) ^ 3 := by
    have hid : 1 + q + q ^ 2 = q * (q + q⁻¹ + 1) := by field_simp [hq0]; ring
    rw [hid, mul_pow, hsum]; push_cast; ring
  have hratio : ratio43 q = ((64 * (1 + c) ^ 2 * c ^ 4 / (2 * c + 1) ^ 3 : ℝ) : ℂ) := by
    rw [ratio43_eq_poly_div hq1, hnum, hden]; push_cast; field_simp [pow_ne_zero 6 hq0, hc_ne]
  rw [hratio, Complex.ofReal_im, Complex.ofReal_re]
  refine ⟨rfl, div_nonneg (by positivity) (pow_pos hc_pos 3).le, ?_⟩
  have hc_le : c ≤ 1 := by nlinarith [mem_C4_iff_coords.mp hq, sq_nonneg q.im]
  have hpoly : 4 * (2 * c + 1) ^ 3 - 27 * (1 + c) ^ 2 * c ^ 4 =
      (1 - c) * (3 * c + 1) * (3 * c ^ 2 + 4 * c + 2) ^ 2 := by ring
  have h1 : 0 ≤ 1 - c := by linarith
  have h2 : 0 ≤ 3 * c + 1 := by dsimp [c] at *; linarith
  have hnn : 0 ≤ 4 * (2 * c + 1) ^ 3 - 27 * (1 + c) ^ 2 * c ^ 4 := by rw [hpoly]; positivity
  rw [div_le_div_iff₀ (pow_pos hc_pos 3) (by norm_num)]; linarith

private lemma star_mem_C4 {u : ℂ} (hu : u ∈ C4) : star u ∈ C4 := by
  rw [mem_C4_iff] at hu ⊢
  exact ⟨by simpa [norm_star] using hu.1, by simpa using hu.2⟩

private lemma poly_prod_four (a b c d : ℂ) :
    (X - C a) * (X - C b) * (X - C c) * (X - C d) =
      X ^ 4 + C (-(a + b + c + d)) * X ^ 3 +
        C (a * b + a * c + a * d + b * c + b * d + c * d) * X ^ 2 +
        C (-(a * b * c + a * b * d + a * c * d + b * c * d)) * X +
        C (a * b * c * d) := by
  simp only [map_neg, map_add, map_mul]; ring

private lemma c5_poly_eq (q : ℂ) :
    1 + q + star q + q ^ 2 + star q ^ 2 + q ^ 2 * star q + q * star q ^ 2 +
        q ^ 2 * star q ^ 2 =
      ((1 + 2 * q.re + 2 * q.re ^ 2 + 2 * q.re ^ 3 + q.re ^ 4 -
        2 * q.im ^ 2 + 2 * q.re * q.im ^ 2 + 2 * q.re ^ 2 * q.im ^ 2 + q.im ^ 4 : ℝ) : ℂ) := by
  push_cast; apply Complex.ext <;> simp [pow_succ] <;> ring

private lemma lemma_kab_vieta_roots {x₁ x₂ x₃ x₄ : ℂ} (hx₁ : x₁ ≠ 0)
    (hE2 : x₁ * x₂ + x₁ * x₃ + x₁ * x₄ + x₂ * x₃ + x₂ * x₄ + x₃ * x₄ = 0)
    (hE3 : x₁ * x₂ * x₃ + x₁ * x₂ * x₄ + x₁ * x₃ * x₄ + x₂ * x₃ * x₄ = 0) :
    let u := x₂ / x₁; let q := x₃ / x₁
    (u ^ 2 + u + 1) * q ^ 2 + u * (u + 1) * q + u ^ 2 = 0 := by
  dsimp; field_simp [hx₁]
  linear_combination (x₂ * x₃ + x₁ * x₂ + x₁ * x₃) * hE2 - (x₁ + x₂ + x₃) * hE3

/-- Vieta reduction for any root enumeration `t : Fin 4 → ℂ` of `A₀ X^4 + B₀ X^3 + 1` (`A₀ ≠ 0`). -/
theorem lemma_kab_vieta {A₀ B₀ : ℂ} (hA₀ : A₀ ≠ 0) {t : Fin 4 → ℂ}
    (ht : IsRootEnumeration (C A₀ * X ^ 4 + C B₀ * X ^ 3 + 1) t) :
    (∀ i : Fin 4, t i ≠ 0) ∧
      (let u := t 1 / t 0; let q₃ := t 2 / t 0; let q₄ := t 3 / t 0
       (u ^ 2 + u + 1) * q₃ ^ 2 + u * (u + 1) * q₃ + u ^ 2 = 0 ∧
         (u ^ 2 + u + 1) * q₄ ^ 2 + u * (u + 1) * q₄ + u ^ 2 = 0 ∧
         (u ^ 2 + u + 1) * (q₃ + q₄) = -u * (u + 1) ∧
         (u ^ 2 + u + 1) * (q₃ * q₄) = u ^ 2) := by
  let P : ℂ[X] := C A₀ * X ^ 4 + C B₀ * X ^ 3 + 1
  have ht' : IsRootEnumeration P t := ht
  have hP_deg : P.natDegree = 4 := by
    refine le_antisymm (by dsimp [P]; compute_degree!) (le_natDegree_of_ne_zero ?_)
    dsimp [P]
    simp only [coeff_C_mul_X_pow, coeff_one]
    norm_num
    exact hA₀
  have hP_lc : P.leadingCoeff = A₀ := by
    rw [leadingCoeff, hP_deg]
    dsimp [P]
    simp only [coeff_C_mul_X_pow, coeff_one]
    norm_num
  have hfac := ht'.eq_C_mul_prod_X_sub_C (by
    rw [Algebra.algebraMap_self, Polynomial.map_id, hP_deg, Fintype.card_fin])
  simp only [Algebra.algebraMap_self, Polynomial.map_id, hP_lc, Fin.prod_univ_four] at hfac
  have hprod_eq : C A₀ * ((X - C (t 0)) * (X - C (t 1)) * (X - C (t 2)) * (X - C (t 3))) =
      P := by simpa [mul_assoc] using hfac.symm
  have hprod_exp :
      C A₀ * X ^ 4 + C (A₀ * -(t 0 + t 1 + t 2 + t 3)) * X ^ 3 +
          C (A₀ * (t 0 * t 1 + t 0 * t 2 + t 0 * t 3 + t 1 * t 2 + t 1 * t 3 + t 2 * t 3)) *
            X ^ 2 +
          C (A₀ * -(t 0 * t 1 * t 2 + t 0 * t 1 * t 3 + t 0 * t 2 * t 3 + t 1 * t 2 * t 3)) *
            X +
          C (A₀ * (t 0 * t 1 * t 2 * t 3)) = P := by
    rw [← hprod_eq, poly_prod_four]
    simp only [map_neg, map_add, map_mul]; ring
  have h0 : A₀ * (t 0 * t 1 * t 2 * t 3) = 1 := by
    have hc := congrArg (fun p : ℂ[X] ↦ p.coeff 0) hprod_exp
    dsimp [P] at hc
    simp only [coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, coeff_one] at hc
    simpa using hc
  have ht_ne : ∀ i : Fin 4, t i ≠ 0 := by
    intro i hi
    match i with
    | 0 => simp [hi] at h0
    | 1 => simp [hi] at h0
    | 2 => simp [hi] at h0
    | 3 => simp [hi] at h0
  have hE2 : t 0 * t 1 + t 0 * t 2 + t 0 * t 3 + t 1 * t 2 + t 1 * t 3 + t 2 * t 3 = 0 := by
    have hc := congrArg (fun p : ℂ[X] ↦ p.coeff 2) hprod_exp
    dsimp [P] at hc
    simp only [coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, coeff_one] at hc
    have hmul : A₀ * (t 0 * t 1 + t 0 * t 2 + t 0 * t 3 + t 1 * t 2 + t 1 * t 3 + t 2 * t 3) =
        0 := by simpa using hc
    exact (mul_eq_zero.mp hmul).resolve_left hA₀
  have hE3 : t 0 * t 1 * t 2 + t 0 * t 1 * t 3 + t 0 * t 2 * t 3 + t 1 * t 2 * t 3 = 0 := by
    have hc := congrArg (fun p : ℂ[X] ↦ p.coeff 1) hprod_exp
    dsimp [P] at hc
    simp only [coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, coeff_one] at hc
    have hmul : A₀ * -(t 0 * t 1 * t 2 + t 0 * t 1 * t 3 + t 0 * t 2 * t 3 + t 1 * t 2 * t 3) =
        0 := by simpa using hc
    rw [mul_neg, neg_eq_zero, mul_eq_zero] at hmul
    exact hmul.resolve_left hA₀
  refine ⟨ht_ne, ⟨lemma_kab_vieta_roots (x₄ := t 3) (ht_ne 0) hE2 hE3,
    lemma_kab_vieta_roots (x₄ := t 2) (ht_ne 0) (by linear_combination hE2)
      (by linear_combination hE3), ?_, ?_⟩⟩
  · field_simp [ht_ne 0]
    linear_combination (t 0 + t 1) * hE2 - hE3
  · field_simp [ht_ne 0]
    linear_combination (t 0 + t 1) * hE3 - (t 0 * t 1) * hE2

/-- Forward curve link (`C4 → C5`): if `u ∈ C4` and `(u^2 + u + 1) q^2 + u(u + 1) q + u^2 = 0`,
then `q ∈ C5`. -/
theorem lemma_kab_C4_to_C5 {u q : ℂ} (hu : u ∈ C4)
    (hq : (u ^ 2 + u + 1) * q ^ 2 + u * (u + 1) * q + u ^ 2 = 0) : q ∈ C5 := by
  by_cases hqm1 : q = -1
  · rw [hqm1, mem_C5_iff]; norm_num
  obtain ⟨hnorm, hre_ge⟩ := mem_C4_iff.mp hu
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; exact one_ne_zero)
  have hq0 : q ≠ 0 := fun h0 ↦ hu0 (by simpa [h0] using hq)
  obtain ⟨v, hv2⟩ := IsAlgClosed.exists_pow_nat_eq u (by norm_num : 0 < 2)
  have hv_norm : ‖v‖ = 1 := by
    have hns : ‖v‖ ^ 2 = 1 := by rw [← norm_pow, hv2, hnorm]
    nlinarith [norm_nonneg v]
  have hv0 : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv_norm]; exact one_ne_zero)
  have hv_inv : v⁻¹ = star v := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hv_norm]; simp
  have hu_inv : u⁻¹ = star u := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hnorm]; simp
  set c : ℝ := u.re; set m : ℝ := v.re
  have h2c1 : u + 1 + u⁻¹ = ((2 * c + 1 : ℝ) : ℂ) := by
    rw [hu_inv]; apply Complex.ext
    · simp [c]; ring
    · simp
  have h2m : v + v⁻¹ = ((2 * m : ℝ) : ℂ) := by
    rw [hv_inv]; apply Complex.ext
    · simp [m]; ring
    · simp
  have hm2 : m ^ 2 = (c + 1) / 2 := by
    have h4m : (((2 * m) ^ 2 : ℝ) : ℂ) = ((2 * c + 2 : ℝ) : ℂ) := by
      calc (((2 * m) ^ 2 : ℝ) : ℂ) = (((2 * m : ℝ) : ℂ)) ^ 2 := Complex.ofReal_pow (2 * m) 2
        _ = (v + v⁻¹) ^ 2 := by rw [h2m]
        _ = u + 1 + u⁻¹ + 1 := by rw [← hv2]; field_simp [hv0]; ring
        _ = ((2 * c + 1 : ℝ) : ℂ) + 1 := by rw [h2c1]
        _ = ((2 * c + 2 : ℝ) : ℂ) := by push_cast; ring
    linarith [Complex.ofReal_injective h4m]
  have hc_pos : 0 < 2 * c + 1 := by dsimp [c] at *; linarith
  have hdisc : m ^ 2 ≤ 2 * c + 1 := by rw [hm2]; dsimp [c] at *; linarith
  set z : ℂ := q / v
  have hqz : q = v * z := (mul_div_cancel₀ q hv0).symm
  have hz_quad : ((2 * c + 1 : ℝ) : ℂ) * z ^ 2 + ((2 * m : ℝ) : ℂ) * z + 1 = 0 := by
    have hdiv : ((2 * c + 1 : ℝ) : ℂ) * z ^ 2 + ((2 * m : ℝ) : ℂ) * z + 1 =
        ((u ^ 2 + u + 1) * q ^ 2 + u * (u + 1) * q + u ^ 2) / u ^ 2 := by
      rw [← h2c1, ← h2m, hqz, ← hv2]; field_simp [hv0]
    rw [hdiv, hq, zero_div]
  have hz_sum : z + star z = -((2 * m / (2 * c + 1) : ℝ) : ℂ) := by
    have him := congrArg Complex.im hz_quad
    have hre := congrArg Complex.re hz_quad
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Complex.one_im, Complex.zero_im, sq, Complex.mul_re] at him
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.one_re, Complex.zero_re, sq, Complex.mul_im] at hre
    have hxz : z.re = -m / (2 * c + 1) := by
      by_cases hy : z.im = 0
      · rw [hy, mul_zero, sub_zero] at hre
        have hsq : ((2 * c + 1) * z.re + m) ^ 2 =
            (2 * c + 1) * ((2 * c + 1) * (z.re * z.re) + 2 * m * z.re + 1) +
              (m ^ 2 - (2 * c + 1)) := by ring
        rw [hre, mul_zero, zero_add] at hsq
        have hle0 : ((2 * c + 1) * z.re + m) ^ 2 ≤ 0 := by linarith [hdisc]
        exact eq_div_of_mul_eq hc_pos.ne'
          (by linarith [sq_eq_zero_iff.mp (le_antisymm hle0 (sq_nonneg _))])
      · have him2 : z.im * (2 * ((2 * c + 1) * z.re + m)) = 0 := by linarith
        exact eq_div_of_mul_eq hc_pos.ne'
          (by linarith [(mul_eq_zero.mp him2).resolve_left hy])
    apply Complex.ext
    · simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re]
      change z.re + z.re = -(2 * m / (2 * c + 1))
      rw [hxz]; ring
    · simp only [Complex.add_im, Complex.neg_im, Complex.ofReal_im, neg_zero]
      change z.im + -z.im = 0
      ring
  have hz_prod : z * star z = ((1 / (2 * c + 1) : ℝ) : ℂ) := by
    have hc_ne : 2 * (c : ℂ) + 1 ≠ 0 := by exact_mod_cast hc_pos.ne'
    have hz_eq : star z = -((2 * m / (2 * c + 1) : ℝ) : ℂ) - z := by linear_combination hz_sum
    have hid : z * (-((2 * m / (2 * c + 1) : ℝ) : ℂ) - z) =
        ((1 / (2 * c + 1) : ℝ) : ℂ) -
          (((2 * c + 1 : ℝ) : ℂ) * z ^ 2 + ((2 * m : ℝ) : ℂ) * z + 1) /
            ((2 * c + 1 : ℝ) : ℂ) := by
      push_cast; field_simp [hc_ne]; ring
    rw [hz_eq, hid, hz_quad, zero_div, sub_zero]
  set s : ℂ := star q
  have hs0 : s ≠ 0 := by simpa [s] using hq0
  have h1q : 1 + q ≠ 0 := fun h ↦ hqm1 (by linear_combination h)
  have hD_ne : v ^ 2 + 1 + v⁻¹ ^ 2 ≠ 0 := by
    have hD_eq : v ^ 2 + 1 + v⁻¹ ^ 2 = ((2 * c + 1 : ℝ) : ℂ) := by
      rw [← h2c1, ← hv2, inv_pow]
    rw [hD_eq]; exact_mod_cast hc_pos.ne'
  have hc_ne : 2 * (c : ℂ) + 1 ≠ 0 := by exact_mod_cast hc_pos.ne'
  have hD_eq' : ((2 * c + 1 : ℝ) : ℂ) = v ^ 2 + 1 + v⁻¹ ^ 2 := by
    rw [← h2c1, ← hv2, inv_pow]
  have hzstar : z * star z * (v ^ 2 + 1 + v⁻¹ ^ 2) = 1 := by
    have h1 : z * star z * ((2 * c + 1 : ℝ) : ℂ) = 1 := by
      rw [hz_prod]; push_cast; field_simp [hc_ne]
    rwa [hD_eq'] at h1
  have hzzstar : (z + star z) * (v ^ 2 + 1 + v⁻¹ ^ 2) = -(v + v⁻¹) := by
    have h1 : (z + star z) * ((2 * c + 1 : ℝ) : ℂ) = -((2 * m : ℝ) : ℂ) := by
      rw [hz_sum, ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_neg]
      congr 1; field_simp [hc_pos.ne']
    rwa [hD_eq', ← h2m] at h1
  have h_lin : v * (z + star z) + (v ^ 2 + 1) * (z * star z) = 0 := by
    apply mul_left_cancel₀ hD_ne
    calc (v ^ 2 + 1 + v⁻¹ ^ 2) * (v * (z + star z) + (v ^ 2 + 1) * (z * star z))
        = v * ((z + star z) * (v ^ 2 + 1 + v⁻¹ ^ 2)) +
            (v ^ 2 + 1) * (z * star z * (v ^ 2 + 1 + v⁻¹ ^ 2)) := by ring
      _ = v * -(v + v⁻¹) + (v ^ 2 + 1) * 1 := by rw [hzzstar, hzstar]
      _ = 1 - v * v⁻¹ := by ring
      _ = (v ^ 2 + 1 + v⁻¹ ^ 2) * 0 := by rw [mul_inv_cancel₀ hv0, sub_self, mul_zero]
  have hu_eq : u = -(q * (1 + s)) / (s * (1 + q)) := by
    rw [eq_div_iff (mul_ne_zero hs0 h1q), ← hv2, hqz,
      show s = v⁻¹ * star z by
        dsimp [s]; rw [hqz, map_mul, show (starRingEnd ℂ) v = v⁻¹ from hv_inv.symm]]
    have hrel : v ^ 2 * (v⁻¹ * star z * (1 + v * z)) + v * z * (1 + v⁻¹ * star z) =
        v * (z + star z) + (v ^ 2 + 1) * (z * star z) := by field_simp [hv0]; ring
    linear_combination hrel + h_lin
  set c5 : ℂ := 1 + q + s + q ^ 2 + s ^ 2 + q ^ 2 * s + q * s ^ 2 + q ^ 2 * s ^ 2
  have hc5_id : (u ^ 2 + u + 1) * q ^ 2 + u * (u + 1) * q + u ^ 2 =
      q ^ 2 * c5 / (s ^ 2 * (1 + q) ^ 2) := by
    rw [hu_eq]; dsimp [c5]; field_simp [hs0, h1q]; ring
  rw [hq] at hc5_id
  have hc5_zero : c5 = 0 := by
    rw [eq_comm, div_eq_zero_iff] at hc5_id
    have hmul0 := hc5_id.resolve_right (mul_ne_zero (pow_ne_zero 2 hs0) (pow_ne_zero 2 h1q))
    exact (mul_eq_zero.mp hmul0).resolve_left (pow_ne_zero 2 hq0)
  rw [mem_C5_iff]
  exact Complex.ofReal_injective
    ((c5_poly_eq q).symm.trans (hc5_zero.trans Complex.ofReal_zero.symm))

/-- Reverse curve link (`C5 → C4`): every `q ∈ C5` corresponds to some `u ∈ C4` satisfying
`(u^2 + u + 1) q^2 + u(u + 1) q + u^2 = 0`. -/
theorem lemma_kab_C5_to_C4 {q : ℂ} (hq : q ∈ C5) :
    ∃ u ∈ C4, (u ^ 2 + u + 1) * q ^ 2 + u * (u + 1) * q + u ^ 2 = 0 := by
  by_cases hqm1 : q = -1
  · refine ⟨Complex.I, mem_C4_iff.mpr ⟨Complex.norm_I, by simp; norm_num⟩, ?_⟩
    rw [hqm1]; linear_combination Complex.I_sq
  have hc5_real := mem_C5_iff.mp hq
  have h1q : 1 + q ≠ 0 := fun h ↦ hqm1 (by linear_combination h)
  have hq0 : q ≠ 0 := fun h0 ↦ by rw [h0] at hc5_real; norm_num at hc5_real
  set s : ℂ := star q
  have hs0 : s ≠ 0 := by simpa [s] using hq0
  have hstar_1q : 1 + s = star (1 + q) := by simp [s]
  have h1s : 1 + s ≠ 0 := by rw [hstar_1q, ne_eq, star_eq_zero]; exact h1q
  set c5 : ℂ := 1 + q + s + q ^ 2 + s ^ 2 + q ^ 2 * s + q * s ^ 2 + q ^ 2 * s ^ 2
  have hc5 : c5 = 0 := by rw [show c5 = _ from c5_poly_eq q, hc5_real, Complex.ofReal_zero]
  let u : ℂ := -(q * (1 + s)) / (s * (1 + q))
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_div, norm_neg, norm_mul, norm_mul, show ‖s‖ = ‖q‖ by simp [s], hstar_1q, norm_star]
    field_simp [norm_ne_zero_iff.mpr hq0, norm_ne_zero_iff.mpr h1q]
  have hu_re : -1 / 3 ≤ u.re := by
    have hstar_u : star u = -(s * (1 + q)) / (q * (1 + s)) := by simp [u, s]
    have hsum_u : u + star u = ((2 * u.re : ℝ) : ℂ) := by
      apply Complex.ext
      · simp; ring
      · simp
    let num_re : ℂ :=
      2 * q * s * (1 + q) * (1 + s) - 3 * (q ^ 2 * (1 + s) ^ 2 + s ^ 2 * (1 + q) ^ 2)
    have hid_re : 4 * c5 + num_re = (q + s + 2) ^ 2 := by dsimp [c5, num_re]; ring
    have hnum_eq : num_re = (((2 * q.re + 2) ^ 2 : ℝ) : ℂ) := by
      rw [hc5, mul_zero, zero_add] at hid_re
      have hqs : q + s + 2 = ((2 * q.re + 2 : ℝ) : ℂ) := by
        apply Complex.ext
        · simp [s]; ring
        · simp [s]
      rw [hid_re, hqs, ← Complex.ofReal_pow]
    have hden_eq : q * s * (1 + q) * (1 + s) =
        ((Complex.normSq q * Complex.normSq (1 + q) : ℝ) : ℂ) := by
      have h1 : q * s = (Complex.normSq q : ℂ) := by simpa [s] using Complex.mul_conj q
      have h2 : (1 + q) * (1 + s) = (Complex.normSq (1 + q) : ℂ) := by
        rw [hstar_1q]; simpa using Complex.mul_conj (1 + q)
      rw [mul_assoc (q * s), h1, h2, ← Complex.ofReal_mul]
    have h3u : 3 * (u + star u) + 2 = num_re / (q * s * (1 + q) * (1 + s)) := by
      rw [hstar_u]; dsimp [u, num_re]; field_simp [hq0, hs0, h1q, h1s]; ring
    rw [hsum_u, hnum_eq, hden_eq, ← Complex.ofReal_div] at h3u
    have hre_eq : 3 * (2 * u.re) + 2 =
        (2 * q.re + 2) ^ 2 / (Complex.normSq q * Complex.normSq (1 + q)) :=
      Complex.ofReal_injective (by simpa using h3u)
    have hden_pos : 0 < Complex.normSq q * Complex.normSq (1 + q) :=
      mul_pos (Complex.normSq_pos.mpr hq0) (Complex.normSq_pos.mpr h1q)
    linarith [div_nonneg (sq_nonneg (2 * q.re + 2)) hden_pos.le]
  refine ⟨u, mem_C4_iff.mpr ⟨hu_norm, hu_re⟩, ?_⟩
  have hid : (u ^ 2 + u + 1) * q ^ 2 + u * (u + 1) * q + u ^ 2 =
      q ^ 2 * c5 / (s ^ 2 * (1 + q) ^ 2) := by dsimp [u, c5]; field_simp [hs0, h1q]; ring
  rw [hid, hc5, mul_zero, zero_div]

/-- Every point `q ∈ C5` satisfies `(ratio43 q).im = 0` and `0 ≤ (ratio43 q).re ≤ 256 / 27`. -/
theorem ratio43_im_eq_zero_of_mem_C5 {q : ℂ} (hq : q ∈ C5) :
    (ratio43 q).im = 0 ∧ 0 ≤ (ratio43 q).re ∧ (ratio43 q).re ≤ 256 / 27 := by
  by_cases hqm1 : q = -1
  · rw [hqm1, ratio43_def]; norm_num
  have hc5_real := mem_C5_iff.mp hq
  have hq0 : q ≠ 0 := fun h0 ↦ by rw [h0] at hc5_real; norm_num at hc5_real
  have hq1 : q ≠ 1 := fun h1 ↦ by rw [h1] at hc5_real; norm_num at hc5_real
  obtain ⟨u, hu_C4, hrel⟩ := lemma_kab_C5_to_C4 hq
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
  · obtain ⟨hu_norm, hu_re⟩ := mem_C4_iff.mp hu_C4
    have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm]; exact one_ne_zero)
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
    exact ratio43_im_eq_zero_of_mem_C4 hu_C4

private lemma conj_pair_div_mem_C4 {p y r₀ : ℝ} (hr₀ : 0 < r₀)
    (hprod : ((-p / 2 : ℝ) + Complex.I * (y : ℂ)) * ((-p / 2 : ℝ) - Complex.I * (y : ℂ)) =
      ((r₀ ^ 2 : ℝ) : ℂ))
    (hre : -1 / 3 ≤ (p ^ 2 / 4 - y ^ 2) / r₀ ^ 2) :
    let x₁ : ℂ := (-p / 2 : ℝ) + Complex.I * (y : ℂ)
    let x₂ : ℂ := (-p / 2 : ℝ) - Complex.I * (y : ℂ)
    x₁ ≠ 0 ∧ x₂ ≠ 0 ∧ x₁ / x₂ ∈ C4 ∧ x₂ / x₁ ∈ C4 := by
  intro x₁ x₂
  have hx1_ne : x₁ ≠ 0 := fun h0 ↦ by
    have h1 : x₁ * x₂ = ((r₀ ^ 2 : ℝ) : ℂ) := hprod
    rw [h0, zero_mul] at h1
    exact Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hr₀.ne') h1.symm
  have hx2_star : x₂ = star x₁ := by
    apply Complex.ext
    · change x₂.re = x₁.re; simp [x₁, x₂]
    · change x₂.im = -x₁.im; simp [x₁, x₂]
  have hx2_ne : x₂ ≠ 0 := by rwa [hx2_star, star_ne_zero]
  have hnorm1 : ‖x₁‖ = r₀ := by
    have h1 : x₁ * (starRingEnd ℂ) x₁ = ((r₀ ^ 2 : ℝ) : ℂ) := by
      rw [show (starRingEnd ℂ) x₁ = x₂ from hx2_star.symm]; exact hprod
    rw [Complex.mul_conj] at h1
    have hsq : ‖x₁‖ ^ 2 = r₀ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]; exact Complex.ofReal_injective h1
    nlinarith [norm_nonneg x₁]
  have hnorm2 : ‖x₂‖ = r₀ := by rw [hx2_star, norm_star, hnorm1]
  have hx12 : x₁ / x₂ ∈ C4 := by
    rw [mem_C4_iff, norm_div, hnorm1, hnorm2, div_self hr₀.ne']
    refine ⟨rfl, ?_⟩
    have hdiv : x₁ / x₂ = x₁ ^ 2 / ((r₀ ^ 2 : ℝ) : ℂ) := by
      have h1 : x₁ * x₂ = ((r₀ ^ 2 : ℝ) : ℂ) := hprod
      rw [← h1, sq, mul_div_mul_left _ _ hx1_ne]
    have hx1_sq_re : (x₁ ^ 2).re = p ^ 2 / 4 - y ^ 2 := by
      dsimp [x₁]; simp [sq]; ring
    rw [hdiv, Complex.div_ofReal_re, hx1_sq_re]
    exact hre
  have hx21 : x₂ / x₁ ∈ C4 := by
    rw [show x₂ / x₁ = star (x₁ / x₂) by rw [hx2_star]; simp]
    exact star_mem_C4 hx12
  exact ⟨hx1_ne, hx2_ne, hx12, hx21⟩

/-- Repaired root-ratio characterization for `C A₀ * X^4 + C B₀ * X^3 + 1` whenever
`B₀ ^ 4 / A₀ ^ 3 = (r : ℂ)` with `0 < r ≤ 256 / 27`. -/
theorem lemma_kab_repaired_of_ratio {A₀ B₀ : ℂ} (hA₀ : A₀ ≠ 0) {r : ℝ}
    (hr_pos : 0 < r) (hr_le : r ≤ 256 / 27) (hr_eq : B₀ ^ 4 / A₀ ^ 3 = (r : ℂ))
    {t : Fin 4 → ℂ} (ht : IsRootEnumeration (C A₀ * X ^ 4 + C B₀ * X ^ 3 + 1) t) :
    ∀ i j : Fin 4, t i / t j ∈ C4 ∪ C5 := by
  let w_r : ℝ := r ^ (1 / 4 : ℝ)
  have hw_pos : 0 < w_r := Real.rpow_pos_of_pos hr_pos _
  have hw4 : w_r ^ 4 = r := by
    dsimp [w_r]; rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le]; norm_num
  have hw4_c : (w_r : ℂ) ^ 4 = (r : ℂ) := by exact_mod_cast hw4
  obtain ⟨ζ, hζ4⟩ := IsAlgClosed.exists_pow_nat_eq A₀ (by norm_num : 0 < 4)
  have hζ0 : ζ ≠ 0 := fun h0 ↦ hA₀ (by rw [h0, zero_pow (by norm_num)] at hζ4; exact hζ4.symm)
  let η : ℂ := (B₀ / ζ ^ 3) / (w_r : ℂ)
  have hη4 : η ^ 4 = 1 := by
    dsimp [η]; rw [div_pow, div_pow, ← pow_mul, show 3 * 4 = 4 * 3 by rfl, pow_mul, hζ4,
      hw4_c, hr_eq, div_self (Complex.ofReal_ne_zero.mpr hr_pos.ne')]
  have hη0 : η ≠ 0 := fun h0 ↦ by rw [h0, zero_pow (by norm_num)] at hη4; norm_num at hη4
  let ζ' : ℂ := η⁻¹ * ζ
  have hζ'0 : ζ' ≠ 0 := mul_ne_zero (inv_ne_zero hη0) hζ0
  have hζ'4 : ζ' ^ 4 = A₀ := by dsimp [ζ']; rw [mul_pow, inv_pow, hη4, inv_one, one_mul, hζ4]
  have hBζ' : B₀ / ζ' ^ 3 = (w_r : ℂ) := by
    have hη_eq : B₀ / ζ ^ 3 = η * (w_r : ℂ) := by
      dsimp [η]; field_simp [Complex.ofReal_ne_zero.mpr hw_pos.ne']
    dsimp [ζ']; rw [mul_pow, inv_pow, div_mul_eq_div_div_swap, div_inv_eq_mul, hη_eq]
    calc η * (w_r : ℂ) * η ^ 3 = η ^ 4 * (w_r : ℂ) := by ring
      _ = (w_r : ℂ) := by rw [hη4, one_mul]
  let g : ℝ → ℝ := fun a ↦ (a - 1) ^ 4 * (a + 1) ^ 2 / a ^ 3
  have hg_cont : ContinuousOn g (Set.Icc 1 3) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦ pow_ne_zero 3 (by linarith [hx.1])
  obtain ⟨a, ⟨ha1, ha3⟩, ha_eq⟩ := intermediate_value_Ioc (by norm_num : (1 : ℝ) ≤ 3) hg_cont
    ⟨by dsimp [g]; norm_num; exact hr_pos, by dsimp [g]; norm_num; exact hr_le⟩
  have ha0 : 0 < a := by linarith
  let R : ℝ := a ^ (1 / 4 : ℝ)
  have hR_pos : 0 < R := Real.rpow_pos_of_pos ha0 _
  have hR4 : R ^ 4 = a := by
    dsimp [R]; rw [← Real.rpow_natCast, ← Real.rpow_mul ha0.le]; norm_num
  let p₁ : ℝ := R * Real.sqrt (a + 1); let p₂ : ℝ := -(R⁻¹ ^ 3) * Real.sqrt (a + 1)
  have hsqrt_a1 : Real.sqrt (a + 1) ^ 2 = a + 1 := Real.sq_sqrt (by linarith)
  have hp_sum_pos : 0 < p₁ + p₂ := by
    have heq : p₁ + p₂ = (R ^ 4 - 1) * Real.sqrt (a + 1) / R ^ 3 := by
      dsimp [p₁, p₂]; field_simp [hR_pos.ne']; ring
    rw [heq, hR4]
    exact div_pos (mul_pos (by linarith) (Real.sqrt_pos.mpr (by linarith))) (pow_pos hR_pos 3)
  have hp_sum : p₁ + p₂ = w_r := by
    have hp_sum4 : (p₁ + p₂) ^ 4 = w_r ^ 4 := by
      have h1 : p₁ + p₂ = (R ^ 4 - 1) * Real.sqrt (a + 1) / R ^ 3 := by
        dsimp [p₁, p₂]; field_simp [hR_pos.ne']; ring
      have heq : (p₁ + p₂) ^ 4 = (R ^ 4 - 1) ^ 4 * (Real.sqrt (a + 1) ^ 2) ^ 2 / (R ^ 4) ^ 3 := by
        rw [h1, div_pow, mul_pow,
          show Real.sqrt (a + 1) ^ 4 = (Real.sqrt (a + 1) ^ 2) ^ 2 by ring,
          show (R ^ 3) ^ 4 = (R ^ 4) ^ 3 by ring]
      rw [heq, hR4, hsqrt_a1]; exact ha_eq.trans hw4.symm
    have hp2 : (p₁ + p₂) ^ 2 = w_r ^ 2 := by nlinarith [sq_nonneg (p₁ + p₂), sq_nonneg w_r]
    nlinarith
  let y₁ : ℝ := R / 2 * Real.sqrt (3 - a); let y₂ : ℝ := R⁻¹ / 2 * Real.sqrt ((3 * a - 1) / a)
  have hy1_sq : y₁ ^ 2 = R ^ 2 * (3 - a) / 4 := by
    dsimp [y₁]; rw [mul_pow, div_pow, Real.sq_sqrt (by linarith)]; ring
  have hy2_sq : y₂ ^ 2 = R⁻¹ ^ 2 * ((3 * a - 1) / a) / 4 := by
    dsimp [y₂]; rw [mul_pow, div_pow, Real.sq_sqrt (div_nonneg (by linarith) ha0.le)]; ring
  let α₁ : ℂ := (-p₁ / 2 : ℝ) + Complex.I * (y₁ : ℂ)
  let α₂ : ℂ := (-p₁ / 2 : ℝ) - Complex.I * (y₁ : ℂ)
  let β₁ : ℂ := (-p₂ / 2 : ℝ) + Complex.I * (y₂ : ℂ)
  let β₂ : ℂ := (-p₂ / 2 : ℝ) - Complex.I * (y₂ : ℂ)
  have hp1_sq : p₁ ^ 2 = R ^ 2 * (a + 1) := by dsimp [p₁]; rw [mul_pow, hsqrt_a1]
  have hp2_sq : p₂ ^ 2 = R⁻¹ ^ 2 * ((a + 1) / a) := by
    have hexp : R⁻¹ ^ (3 * 2) = R⁻¹ ^ 2 * (R ^ 4)⁻¹ := by rw [← inv_pow]; ring
    dsimp [p₂]; rw [mul_pow, neg_pow_two, ← pow_mul, hsqrt_a1, hexp, hR4]; ring
  have hα_prod : α₁ * α₂ = ((R ^ 2 : ℝ) : ℂ) := by
    have h1 : α₁ * α₂ = ((p₁ ^ 2 / 4 + y₁ ^ 2 : ℝ) : ℂ) := by
      dsimp [α₁, α₂]; push_cast; linear_combination -y₁ ^ 2 * Complex.I_sq
    rw [h1, hp1_sq, hy1_sq]; congr 1; ring
  have hβ_prod : β₁ * β₂ = ((R⁻¹ ^ 2 : ℝ) : ℂ) := by
    have h1 : β₁ * β₂ = ((p₂ ^ 2 / 4 + y₂ ^ 2 : ℝ) : ℂ) := by
      dsimp [β₁, β₂]; push_cast; linear_combination -y₂ ^ 2 * Complex.I_sq
    rw [h1, hp2_sq, hy2_sq]; congr 1; field_simp [ha0.ne']; ring
  have hα_C4 := conj_pair_div_mem_C4 hR_pos hα_prod (by
    rw [hp1_sq, hy1_sq, show (R ^ 2 * (a + 1) / 4 - R ^ 2 * (3 - a) / 4) / R ^ 2 =
      (a - 1) / 2 by field_simp [hR_pos.ne']; ring]
    linarith)
  have hβ_C4 := conj_pair_div_mem_C4 (inv_pos.mpr hR_pos) hβ_prod (by
    rw [hp2_sq, hy2_sq, show (R⁻¹ ^ 2 * ((a + 1) / a) / 4 - R⁻¹ ^ 2 * ((3 * a - 1) / a) / 4) /
        R⁻¹ ^ 2 = (1 - a) / (2 * a) by field_simp [hR_pos.ne', ha0.ne']; ring,
      div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith)
  have hpoly4 : (X - C α₁) * (X - C α₂) * (X - C β₁) * (X - C β₂) =
      X ^ 4 + C (w_r : ℂ) * X ^ 3 + 1 := by
    have hfac_α : (X - C α₁) * (X - C α₂) = X ^ 2 + C (p₁ : ℂ) * X + C ((R ^ 2 : ℝ) : ℂ) := by
      have hsum : α₁ + α₂ = -(p₁ : ℂ) := by dsimp [α₁, α₂]; push_cast; ring
      calc (X - C α₁) * (X - C α₂) = X ^ 2 - C (α₁ + α₂) * X + C (α₁ * α₂) := by
            simp only [map_add, map_mul]; ring
        _ = X ^ 2 + C (p₁ : ℂ) * X + C ((R ^ 2 : ℝ) : ℂ) := by rw [hsum, hα_prod, map_neg]; ring
    have hfac_β : (X - C β₁) * (X - C β₂) = X ^ 2 + C (p₂ : ℂ) * X + C ((R⁻¹ ^ 2 : ℝ) : ℂ) := by
      have hsum : β₁ + β₂ = -(p₂ : ℂ) := by dsimp [β₁, β₂]; push_cast; ring
      calc (X - C β₁) * (X - C β₂) = X ^ 2 - C (β₁ + β₂) * X + C (β₁ * β₂) := by
            simp only [map_add, map_mul]; ring
        _ = X ^ 2 + C (p₂ : ℂ) * X + C ((R⁻¹ ^ 2 : ℝ) : ℂ) := by
            rw [hsum, hβ_prod, map_neg]; ring
    rw [mul_assoc ((X - C α₁) * (X - C α₂)), hfac_β, hfac_α]
    have hc3 : (p₁ : ℂ) + (p₂ : ℂ) = (w_r : ℂ) := by exact_mod_cast hp_sum
    have hc2 : (p₁ : ℂ) * (p₂ : ℂ) + ((R ^ 2 : ℝ) : ℂ) + ((R⁻¹ ^ 2 : ℝ) : ℂ) = 0 := by
      have hprod_p : p₁ * p₂ + (R ^ 2 + R⁻¹ ^ 2) = 0 := by
        dsimp [p₁, p₂]
        have heq : R * Real.sqrt (a + 1) * (-(R⁻¹ ^ 3) * Real.sqrt (a + 1)) + (R ^ 2 + R⁻¹ ^ 2) =
            (R ^ 4 + 1 - Real.sqrt (a + 1) ^ 2) / R ^ 2 := by field_simp [hR_pos.ne']; ring
        rw [heq, hR4, hsqrt_a1]; simp
      exact_mod_cast (by linarith : p₁ * p₂ + R ^ 2 + R⁻¹ ^ 2 = 0)
    have hc1 : (p₁ : ℂ) * ((R⁻¹ ^ 2 : ℝ) : ℂ) + (p₂ : ℂ) * ((R ^ 2 : ℝ) : ℂ) = 0 := by
      exact_mod_cast (by dsimp [p₁, p₂]; field_simp [hR_pos.ne']; ring :
        p₁ * R⁻¹ ^ 2 + p₂ * R ^ 2 = 0)
    have hc0 : ((R ^ 2 : ℝ) : ℂ) * ((R⁻¹ ^ 2 : ℝ) : ℂ) = 1 := by
      exact_mod_cast (by field_simp [hR_pos.ne'] : R ^ 2 * R⁻¹ ^ 2 = 1)
    calc (X ^ 2 + C (p₁ : ℂ) * X + C ((R ^ 2 : ℝ) : ℂ)) *
          (X ^ 2 + C (p₂ : ℂ) * X + C ((R⁻¹ ^ 2 : ℝ) : ℂ))
        = X ^ 4 + C ((p₁ : ℂ) + (p₂ : ℂ)) * X ^ 3 +
            C ((p₁ : ℂ) * (p₂ : ℂ) + ((R ^ 2 : ℝ) : ℂ) + ((R⁻¹ ^ 2 : ℝ) : ℂ)) * X ^ 2 +
            C ((p₁ : ℂ) * ((R⁻¹ ^ 2 : ℝ) : ℂ) + (p₂ : ℂ) * ((R ^ 2 : ℝ) : ℂ)) * X +
            C (((R ^ 2 : ℝ) : ℂ) * ((R⁻¹ ^ 2 : ℝ) : ℂ)) := by simp only [map_add, map_mul]; ring
      _ = X ^ 4 + C (w_r : ℂ) * X ^ 3 + 1 := by
          rw [hc3, hc2, hc1, hc0, map_zero, zero_mul, zero_mul, add_zero, add_zero, map_one]
  have hE2 : α₁ * α₂ + α₁ * β₁ + α₁ * β₂ + α₂ * β₁ + α₂ * β₂ + β₁ * β₂ = 0 := by
    have hc := congrArg (fun p : ℂ[X] ↦ p.coeff 2) hpoly4
    rw [poly_prod_four] at hc
    simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, coeff_X_pow, coeff_one] at hc
    simpa using hc
  have hE3 : α₁ * α₂ * β₁ + α₁ * α₂ * β₂ + α₁ * β₁ * β₂ + α₂ * β₁ * β₂ = 0 := by
    have hc := congrArg (fun p : ℂ[X] ↦ p.coeff 1) hpoly4
    rw [poly_prod_four] at hc
    simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, coeff_X_pow, coeff_one] at hc
    exact neg_eq_zero.mp (by simpa using hc)
  have hC5 : ∀ x₁ x₂ x₃ x₄ : ℂ, x₁ ≠ 0 → x₂ / x₁ ∈ C4 →
      x₁ * x₂ + x₁ * x₃ + x₁ * x₄ + x₂ * x₃ + x₂ * x₄ + x₃ * x₄ = 0 →
      x₁ * x₂ * x₃ + x₁ * x₂ * x₄ + x₁ * x₃ * x₄ + x₂ * x₃ * x₄ = 0 → x₃ / x₁ ∈ C5 :=
    fun x₁ x₂ x₃ x₄ hx1 hu21 h2 h3 ↦ lemma_kab_C4_to_C5 hu21 (lemma_kab_vieta_roots hx1 h2 h3)
  have h1_C4 : (1 : ℂ) ∈ C4 := mem_C4_iff.mpr ⟨norm_one, by norm_num⟩
  have h_mem : ∀ i : Fin 4, ζ' * t i = α₁ ∨ ζ' * t i = α₂ ∨ ζ' * t i = β₁ ∨ ζ' * t i = β₂ := by
    intro i
    have hroot : (C A₀ * X ^ 4 + C B₀ * X ^ 3 + 1).eval (t i) = 0 := by
      have hr_mem : t i ∈ (C A₀ * X ^ 4 + C B₀ * X ^ 3 + 1).rootSet ℂ := by
        rw [← ht.range_eq_rootSet]; exact ⟨i, rfl⟩
      simpa using (mem_rootSet.mp hr_mem).2
    have hev : (X ^ 4 + C (w_r : ℂ) * X ^ 3 + 1).eval (ζ' * t i) = 0 := by
      have h1 : A₀ * t i ^ 4 + B₀ * t i ^ 3 + 1 =
          (ζ' * t i) ^ 4 + (w_r : ℂ) * (ζ' * t i) ^ 3 + 1 := by
        rw [← hζ'4, ← hBζ']; field_simp [hζ'0]
      simpa [eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_one, h1] using hroot
    rw [← hpoly4] at hev
    simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero] at hev
    rcases hev with ((h | h) | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  intro i j
  rw [show t i / t j = (ζ' * t i) / (ζ' * t j) by rw [mul_div_mul_left _ _ hζ'0]]
  rcases h_mem i with hi | hi | hi | hi <;> rcases h_mem j with hj | hj | hj | hj <;> rw [hi, hj]
  · rw [div_self hα_C4.1]; exact Or.inl h1_C4
  · exact Or.inl hα_C4.2.2.1
  · exact Or.inr (hC5 β₁ β₂ α₁ α₂ hβ_C4.1 hβ_C4.2.2.2
      (by linear_combination hE2) (by linear_combination hE3))
  · exact Or.inr (hC5 β₂ β₁ α₁ α₂ hβ_C4.2.1 hβ_C4.2.2.1
      (by linear_combination hE2) (by linear_combination hE3))
  · exact Or.inl hα_C4.2.2.2
  · rw [div_self hα_C4.2.1]; exact Or.inl h1_C4
  · exact Or.inr (hC5 β₁ β₂ α₂ α₁ hβ_C4.1 hβ_C4.2.2.2
      (by linear_combination hE2) (by linear_combination hE3))
  · exact Or.inr (hC5 β₂ β₁ α₂ α₁ hβ_C4.2.1 hβ_C4.2.2.1
      (by linear_combination hE2) (by linear_combination hE3))
  · exact Or.inr (hC5 α₁ α₂ β₁ β₂ hα_C4.1 hα_C4.2.2.2 hE2 hE3)
  · exact Or.inr (hC5 α₂ α₁ β₁ β₂ hα_C4.2.1 hα_C4.2.2.1
      (by linear_combination hE2) (by linear_combination hE3))
  · rw [div_self hβ_C4.1]; exact Or.inl h1_C4
  · exact Or.inl hβ_C4.2.2.1
  · exact Or.inr (hC5 α₁ α₂ β₂ β₁ hα_C4.1 hα_C4.2.2.2
      (by linear_combination hE2) (by linear_combination hE3))
  · exact Or.inr (hC5 α₂ α₁ β₂ β₁ hα_C4.2.1 hα_C4.2.2.1
      (by linear_combination hE2) (by linear_combination hE3))
  · exact Or.inl hβ_C4.2.2.2
  · rw [div_self hβ_C4.2.1]; exact Or.inl h1_C4

/-- Repaired root-ratio lemma for `(4, 3)`: if `P_n ≠ 0`, `P_n(z₀) = 0`, `A(z₀) ≠ 0`, `B(z₀) ≠ 0`,
and `(B(z₀) ^ 4 / A(z₀) ^ 3).re ≤ 256 / 27`, then every quotient `t i / t j` of roots of
`D(t, z₀) = A(z₀) t^4 + B(z₀) t^3 + 1` lies in `C4 ∪ C5`. -/
theorem lemma_kab_repaired {A B : ℂ[X]} {n : ℕ} {z₀ : ℂ}
    (hP : threeTermRecSeq A B 4 3 n ≠ 0) (hz₀ : (threeTermRecSeq A B 4 3 n).IsRoot z₀)
    (hAz : A.eval z₀ ≠ 0) (hBz : B.eval z₀ ≠ 0)
    (hle : (B.eval z₀ ^ 4 / A.eval z₀ ^ 3).re ≤ 256 / 27)
    {t : Fin 4 → ℂ}
    (ht : IsRootEnumeration (C (A.eval z₀) * X ^ 4 + C (B.eval z₀) * X ^ 3 + 1) t) :
    ∀ i j : Fin 4, t i / t j ∈ C4 ∪ C5 := by
  obtain ⟨him, hre_nn⟩ := thm_43 hP hz₀ hAz hBz
  have hne0 : B.eval z₀ ^ 4 / A.eval z₀ ^ 3 ≠ 0 :=
    div_ne_zero (pow_ne_zero 4 hBz) (pow_ne_zero 3 hAz)
  have hre_pos : 0 < (B.eval z₀ ^ 4 / A.eval z₀ ^ 3).re := by
    rcases eq_or_lt_of_le hre_nn with h0 | hpos
    · exact absurd (Complex.ext h0.symm him) hne0
    · exact hpos
  exact lemma_kab_repaired_of_ratio hAz hre_pos hle (Complex.ext rfl him) ht

end LemmaKab

/-! ### Section 3: Range of `ratio43` on `Omega43` and Modulus Characterization -/

section OmegaAndModulus

private lemma cos_three_mul (θ : ℝ) :
    Real.cos (3 * θ) = 4 * Real.cos θ ^ 3 - 3 * Real.cos θ := by
  rw [show (3 : ℝ) * θ = 2 * θ + θ by ring, Real.cos_add, Real.cos_two_mul, Real.sin_two_mul]
  linear_combination -2 * Real.cos θ * Real.sin_sq_add_cos_sq θ

private lemma cos_four_mul (θ : ℝ) :
    Real.cos (4 * θ) = 8 * Real.cos θ ^ 4 - 8 * Real.cos θ ^ 2 + 1 := by
  rw [show (4 : ℝ) * θ = 2 * (2 * θ) by ring, Real.cos_two_mul, Real.cos_two_mul]
  ring

/-- Reflection symmetry `trig43 (2 * π - θ) = trig43 θ`. -/
theorem trig43_two_mul_sub_eq (θ : ℝ) : trig43 (2 * Real.pi - θ) = trig43 θ := by
  rw [trig43_def, trig43_def, cos_four_mul, cos_four_mul, cos_three_mul, cos_three_mul,
    Real.cos_two_mul, Real.cos_two_mul, Real.cos_two_pi_sub]

private lemma cos_two_pi_div_three_43 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_three]; ring

private lemma cos_four_pi_div_three_43 : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
  rw [show 4 * Real.pi / 3 = 2 * Real.pi - 2 * Real.pi / 3 by ring,
    Real.cos_two_pi_sub, cos_two_pi_div_three_43]

private lemma cos_three_pi_div_two_43 : Real.cos (3 * Real.pi / 2) = 0 := by
  rw [show 3 * Real.pi / 2 = 2 * Real.pi - Real.pi / 2 by ring,
    Real.cos_two_pi_sub, Real.cos_pi_div_two]

private lemma cos_bounds_Ico_43 {θ : ℝ} (hθ : θ ∈ Set.Ico (Real.pi / 2) (2 * Real.pi / 3)) :
    -1 / 2 < Real.cos θ ∧ Real.cos θ ≤ 0 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : Real.pi / 2 ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
  have h2 : θ ∈ Set.Icc 0 Real.pi := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have h3 : 2 * Real.pi / 3 ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
  refine ⟨?_, ?_⟩
  · simpa [cos_two_pi_div_three_43] using Real.strictAntiOn_cos h2 h3 hθ.2
  · simpa [Real.cos_pi_div_two] using Real.strictAntiOn_cos.antitoneOn h1 h2 hθ.1

/-- On `[π/2, 2π/3) ∪ (4π/3, 3π/2]` (excluding the poles `2π/3` and `4π/3`), `trig43 θ` is
nonnegative. -/
theorem trig43_nonneg_of_mem_Omega43_angles {θ : ℝ}
    (hθ : (Real.pi / 2 ≤ θ ∧ θ < 2 * Real.pi / 3) ∨
      (4 * Real.pi / 3 < θ ∧ θ ≤ 3 * Real.pi / 2)) :
    0 ≤ trig43 θ := by
  suffices hleft : ∀ α : ℝ, Real.pi / 2 ≤ α → α < 2 * Real.pi / 3 → 0 ≤ trig43 α by
    rcases hθ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hleft θ h1 h2
    · rw [← trig43_two_mul_sub_eq θ]
      exact hleft (2 * Real.pi - θ) (by linarith) (by linarith)
  intro α h1 hlt
  obtain ⟨hc_lo, hc_hi⟩ := cos_bounds_Ico_43 ⟨h1, hlt⟩
  rw [trig43_eq α (by linarith)]
  exact div_nonneg (by positivity) (pow_pos (by linarith) 3).le

/-- `trig43` maps `[π/2, 2π/3)` onto `[0, ∞)`. -/
theorem trig43_image_Ico_left :
    trig43 '' Set.Ico (Real.pi / 2) (2 * Real.pi / 3) = Set.Ici 0 := by
  ext r
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    exact trig43_nonneg_of_mem_Omega43_angles (Or.inl hθ)
  · intro hr
    rcases eq_or_lt_of_le (Set.mem_Ici.mp hr) with rfl | hpos
    · refine ⟨Real.pi / 2, ⟨le_rfl, by linarith [Real.pi_pos]⟩, ?_⟩
      rw [trig43_eq (Real.pi / 2) (by rw [Real.cos_pi_div_two]; norm_num), Real.cos_pi_div_two]
      norm_num
    · obtain ⟨φ, hφ_mem, hφ_eq⟩ := exists_phi_trig43_two_mul_eq hpos
      exact ⟨2 * φ, ⟨by linarith [hφ_mem.1], by linarith [hφ_mem.2]⟩, hφ_eq⟩

/-- `trig43` maps `(4π/3, 3π/2]` onto `[0, ∞)`. -/
theorem trig43_image_Ioc_right :
    trig43 '' Set.Ioc (4 * Real.pi / 3) (3 * Real.pi / 2) = Set.Ici 0 := by
  rw [← trig43_image_Ico_left]
  ext r
  exact ⟨fun ⟨θ, hθ, h⟩ ↦ ⟨2 * Real.pi - θ, ⟨by linarith [hθ.2], by linarith [hθ.1]⟩,
      by rw [trig43_two_mul_sub_eq, h]⟩,
    fun ⟨θ, hθ, h⟩ ↦ ⟨2 * Real.pi - θ, ⟨by linarith [hθ.2], by linarith [hθ.1]⟩,
      by rw [trig43_two_mul_sub_eq, h]⟩⟩

private lemma exp_I_mul_add_inv_43 (θ : ℝ) :
    Complex.exp (Complex.I * θ) + (Complex.exp (Complex.I * θ))⁻¹ = (2 * Real.cos θ : ℂ) := by
  have h1 : Complex.exp (Complex.I * θ) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h2 : (Complex.exp (Complex.I * θ))⁻¹ =
      (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    rw [← Complex.exp_neg,
      show -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [h2, h1]; ring

/-- `ratio43` maps the punctured arc `{q ∈ Omega43 | q ^ 3 ≠ 1}` (excluding the poles
`q = exp (± 2πi / 3)`) onto the nonnegative real axis `Complex.ofReal '' Set.Ici 0`. -/
theorem ratio43_image_Omega43 :
    ratio43 '' {q ∈ Omega43 | q ^ 3 ≠ 1} = Complex.ofReal '' Set.Ici 0 := by
  ext w
  constructor
  · rintro ⟨q, ⟨hq, hq3⟩, rfl⟩
    obtain ⟨θ, hθ, rfl⟩ := mem_Omega43_iff.mp hq
    have hcos : 2 * Real.cos θ + 1 ≠ 0 := by
      intro h0
      have hq0 : Complex.exp (Complex.I * θ) ≠ 0 := Complex.exp_ne_zero _
      have hquad : Complex.exp (Complex.I * θ) ^ 2 + Complex.exp (Complex.I * θ) + 1 = 0 := by
        have hsum := exp_I_mul_add_inv_43 θ
        have hsum' : Complex.exp (Complex.I * θ) + (Complex.exp (Complex.I * θ))⁻¹ + 1 = 0 := by
          rw [hsum]; exact_mod_cast h0
        have hmul : Complex.exp (Complex.I * θ) ^ 2 + Complex.exp (Complex.I * θ) + 1 =
            Complex.exp (Complex.I * θ) *
              (Complex.exp (Complex.I * θ) + (Complex.exp (Complex.I * θ))⁻¹ + 1) := by
          field_simp [hq0]; ring
        rw [hmul, hsum', mul_zero]
      exact hq3 (sub_eq_zero.mp (by linear_combination (Complex.exp (Complex.I * θ) - 1) * hquad))
    have hθ_strict : (Real.pi / 2 ≤ θ ∧ θ < 2 * Real.pi / 3) ∨
        (4 * Real.pi / 3 < θ ∧ θ ≤ 3 * Real.pi / 2) := by
      rcases hθ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases eq_or_lt_of_le h2 with rfl | hlt
        · exact absurd (by rw [cos_two_pi_div_three_43]; norm_num) hcos
        · exact Or.inl ⟨h1, hlt⟩
      · rcases eq_or_lt_of_le h1 with rfl | hlt
        · exact absurd (by rw [cos_four_pi_div_three_43]; norm_num) hcos
        · exact Or.inr ⟨hlt, h2⟩
    have hcos_ne1 : Real.cos θ ≠ 1 := by
      rcases hθ_strict with hlt | hlt
      · linarith [(cos_bounds_Ico_43 hlt).2]
      · rw [← Real.cos_two_pi_sub]
        linarith [(cos_bounds_Ico_43 (θ := 2 * Real.pi - θ) ⟨by linarith [hlt.2],
          by linarith [hlt.1]⟩).2]
    exact ⟨trig43 θ, trig43_nonneg_of_mem_Omega43_angles hθ_strict,
      (ratio43_exp_eq_trig43 θ hcos hcos_ne1).symm⟩
  · rintro ⟨r, hr, rfl⟩
    rw [← trig43_image_Ico_left] at hr
    obtain ⟨θ, hθ, rfl⟩ := hr
    obtain ⟨hc_lo, hc_hi⟩ := cos_bounds_Ico_43 hθ
    have hq3 : Complex.exp (Complex.I * θ) ^ 3 ≠ 1 := by
      intro hcube
      have hq1 : Complex.exp (Complex.I * θ) ≠ 1 := by
        intro h1
        have hre := congrArg Complex.re h1
        rw [mul_comm, Complex.exp_ofReal_mul_I_re] at hre
        norm_num at hre
        linarith
      have hquad : Complex.exp (Complex.I * θ) ^ 2 + Complex.exp (Complex.I * θ) + 1 = 0 := by
        have hfac : (Complex.exp (Complex.I * θ) - 1) *
            (Complex.exp (Complex.I * θ) ^ 2 + Complex.exp (Complex.I * θ) + 1) = 0 := by
          linear_combination hcube
        exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hq1)
      have hq0 : Complex.exp (Complex.I * θ) ≠ 0 := Complex.exp_ne_zero _
      have hsum' : Complex.exp (Complex.I * θ) + (Complex.exp (Complex.I * θ))⁻¹ + 1 = 0 := by
        have hmul : Complex.exp (Complex.I * θ) *
            (Complex.exp (Complex.I * θ) + (Complex.exp (Complex.I * θ))⁻¹ + 1) = 0 := by
          field_simp [hq0]
          linear_combination hquad
        exact (mul_eq_zero.mp hmul).resolve_left hq0
      rw [exp_I_mul_add_inv_43] at hsum'
      have hre : 2 * Real.cos θ + 1 = 0 := by exact_mod_cast hsum'
      linarith
    refine ⟨Complex.exp (Complex.I * θ),
      ⟨mem_Omega43_iff.mpr ⟨θ, Or.inl ⟨hθ.1, hθ.2.le⟩, rfl⟩, hq3⟩,
      ratio43_exp_eq_trig43 θ (by linarith) (by linarith)⟩

private lemma norm_sq_of_quad_pos {a m : ℝ} (ha : 0 < a) (hm : m ^ 2 ≤ a) {z : ℂ}
    (hz : ((a : ℂ) * z ^ 2 + ((2 * m : ℝ) : ℂ) * z + 1) = 0) : ‖z‖ ^ 2 = 1 / a := by
  have him := congrArg Complex.im hz
  have hre := congrArg Complex.re hz
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero, Complex.one_im, Complex.zero_im, sq, Complex.mul_re] at him
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.one_re, Complex.zero_re, sq, Complex.mul_im] at hre
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  by_cases hy : z.im = 0
  · rw [hy, mul_zero, sub_zero] at hre
    have hid : (a * z.re + m) ^ 2 =
        a * (a * (z.re * z.re) + 2 * m * z.re + 1) + (m ^ 2 - a) := by ring
    rw [hre, mul_zero, zero_add] at hid
    have hle0 : (a * z.re + m) ^ 2 ≤ 0 := by linarith [hm]
    have haz : a * z.re + m = 0 := sq_eq_zero_iff.mp (le_antisymm hle0 (sq_nonneg _))
    have hma : m ^ 2 = a := by rw [haz] at hid; linarith
    have hzx : z.re = -m / a := eq_div_of_mul_eq ha.ne' (by linarith)
    rw [hzx, hy, mul_zero, add_zero]
    field_simp [ha.ne']; nlinarith
  · have him2 : z.im * (2 * (a * z.re + m)) = 0 := by linarith
    have hzx : z.re = -m / a :=
      eq_div_of_mul_eq ha.ne' (by linarith [(mul_eq_zero.mp him2).resolve_left hy])
    have hy2 : a * (z.im * z.im) = a * (z.re * z.re) + 2 * m * z.re + 1 := by linarith
    have hsum : a ^ 2 * (z.re * z.re + z.im * z.im) = a := by
      calc a ^ 2 * (z.re * z.re + z.im * z.im)
          = a ^ 2 * (z.re * z.re) + a * (a * (z.im * z.im)) := by ring
        _ = a ^ 2 * (z.re * z.re) + a * (a * (z.re * z.re) + 2 * m * z.re + 1) := by rw [hy2]
        _ = 2 * (a * z.re) * (a * z.re + m) + a := by ring
        _ = a := by rw [hzx]; field_simp [ha.ne']; ring
    rw [eq_div_iff ha.ne']
    nlinarith [sq_nonneg a]

private lemma quad_im_zero_of_disc_pos {a m : ℝ} (ha : a ≠ 0) (hm : a < m ^ 2) {z : ℂ}
    (hz : ((a : ℂ) * z ^ 2 + ((2 * m : ℝ) : ℂ) * z + 1) = 0) : z.im = 0 := by
  by_contra hy
  have him := congrArg Complex.im hz
  have hre := congrArg Complex.re hz
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero, Complex.one_im, Complex.zero_im, sq, Complex.mul_re] at him
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.one_re, Complex.zero_re, sq, Complex.mul_im] at hre
  have him2 : z.im * (2 * (a * z.re + m)) = 0 := by linarith
  have haz : a * z.re = -m := by linarith [(mul_eq_zero.mp him2).resolve_left hy]
  have hy2 : a ^ 2 * z.im ^ 2 = a - m ^ 2 := by
    have hmul : a * (a * (z.re * z.re - z.im * z.im) + 2 * m * z.re + 1) = 0 := by
      rw [hre, mul_zero]
    linear_combination -hmul + (a * z.re + m) * (by linarith : (a * z.re + m) = 0)
  have hnn : 0 ≤ a ^ 2 * z.im ^ 2 := by positivity
  linarith

/-- Modulus condition for the `(4, 3)` smallest-root ordering: for `u = exp (I * θ)` with
`u ≠ -1` and `u ^ 2 + u + 1 ≠ 0`, any pair `q₃, q₄ : ℂ` satisfying
`q₃ + q₄ = -u * (u + 1) / (u ^ 2 + u + 1)` and `q₃ * q₄ = u ^ 2 / (u ^ 2 + u + 1)` satisfies
`1 ≤ ‖q₃‖ ∧ 1 ≤ ‖q₄‖ ↔ (2 * Real.cos θ + 1) * Real.cos θ ≤ 0`. -/
theorem case43_modulus_ge_one_iff_cos (θ : ℝ)
    (hu1 : Complex.exp (Complex.I * θ) ≠ -1)
    (huq : Complex.exp (Complex.I * θ) ^ 2 + Complex.exp (Complex.I * θ) + 1 ≠ 0)
    {q₃ q₄ : ℂ}
    (hsum : q₃ + q₄ = -Complex.exp (Complex.I * θ) * (Complex.exp (Complex.I * θ) + 1) /
      (Complex.exp (Complex.I * θ) ^ 2 + Complex.exp (Complex.I * θ) + 1))
    (hprod : q₃ * q₄ = Complex.exp (Complex.I * θ) ^ 2 /
      (Complex.exp (Complex.I * θ) ^ 2 + Complex.exp (Complex.I * θ) + 1)) :
    1 ≤ ‖q₃‖ ∧ 1 ≤ ‖q₄‖ ↔ (2 * Real.cos θ + 1) * Real.cos θ ≤ 0 := by
  set u : ℂ := Complex.exp (Complex.I * θ)
  set v : ℂ := Complex.exp (Complex.I * (θ / 2))
  set c : ℝ := Real.cos θ
  set m : ℝ := Real.cos (θ / 2)
  have hv2 : v ^ 2 = u := by
    dsimp [v, u]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]; rw [mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I]
  have hv_norm : ‖v‖ = 1 := by
    dsimp [v]; rw [mul_comm Complex.I _,
      show ((θ : ℂ) / 2) = (((θ / 2 : ℝ) : ℂ)) by push_cast; rfl, Complex.norm_exp_ofReal_mul_I]
  have hu0 : u ≠ 0 := Complex.exp_ne_zero _
  have hv0 : v ≠ 0 := Complex.exp_ne_zero _
  have hu_sum : u + u⁻¹ = (2 * c : ℂ) := exp_I_mul_add_inv_43 θ
  have hv_sum : v + v⁻¹ = ((2 * m : ℝ) : ℂ) := by
    have hv_arg : v = Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) := by
      dsimp [v]; push_cast; rfl
    rw [hv_arg, exp_I_mul_add_inv_43 (θ / 2)]
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]; rfl
  have hm2 : 2 * m ^ 2 = c + 1 := by
    have hc2 := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at hc2
    dsimp [c, m]; linarith
  have hc_ne_m1 : c ≠ -1 := by
    intro hc1
    have hs2 : Real.sin θ ^ 2 = 0 := by
      have hs := Real.sin_sq_add_cos_sq θ
      have hc1' : Real.cos θ = -1 := hc1
      nlinarith
    have hs0 : Real.sin θ = 0 := sq_eq_zero_iff.mp hs2
    have hu_eq : u = -1 := by
      dsimp [u]
      rw [mul_comm Complex.I _, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        show Real.cos θ = -1 from hc1, hs0]
      simp
    exact hu1 hu_eq
  have hc1_pos : 0 < c + 1 :=
    lt_of_le_of_ne (by linarith [Real.neg_one_le_cos θ]) (fun h0 ↦ hc_ne_m1 (by linarith))
  have hquad_u : u ^ 2 + u + 1 = u * ((2 * c + 1 : ℝ) : ℂ) := by
    calc u ^ 2 + u + 1 = u * (u + u⁻¹ + 1) := by field_simp [hu0]; ring
      _ = u * ((2 * c + 1 : ℝ) : ℂ) := by rw [hu_sum]; push_cast; ring
  have h2c1_ne : 2 * c + 1 ≠ 0 := fun h0 ↦ by
    apply huq
    rw [hquad_u, show ((2 * c + 1 : ℝ) : ℂ) = 0 by exact_mod_cast h0, mul_zero]
  have h2c1_c : ((2 * c + 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h2c1_ne
  set z₃ : ℂ := q₃ / v
  set z₄ : ℂ := q₄ / v
  have hz3_norm : ‖z₃‖ = ‖q₃‖ := by dsimp [z₃]; rw [norm_div, hv_norm, div_one]
  have hz4_norm : ‖z₄‖ = ‖q₄‖ := by dsimp [z₄]; rw [norm_div, hv_norm, div_one]
  have hz_sum : z₃ + z₄ = -((2 * m : ℝ) : ℂ) / ((2 * c + 1 : ℝ) : ℂ) := by
    dsimp [z₃, z₄]
    rw [← add_div, hsum, hquad_u, ← hv2]
    have hu_plus : v ^ 2 + 1 = v * ((2 * m : ℝ) : ℂ) := by
      calc v ^ 2 + 1 = v * (v + v⁻¹) := by field_simp [hv0]
        _ = v * ((2 * m : ℝ) : ℂ) := by rw [hv_sum]
    rw [hu_plus]
    field_simp [hv0, h2c1_c]
  have hz_prod : z₃ * z₄ = 1 / ((2 * c + 1 : ℝ) : ℂ) := by
    dsimp [z₃, z₄]
    rw [div_mul_div_comm, ← sq, hv2, hprod, hquad_u]
    field_simp [hu0, h2c1_c]
  have hz_quad : ∀ z ∈ ({z₃, z₄} : Set ℂ),
      ((2 * c + 1 : ℝ) : ℂ) * z ^ 2 + ((2 * m : ℝ) : ℂ) * z + 1 = 0 := by
    intro z hz
    have hfac : ((2 * c + 1 : ℝ) : ℂ) * ((z - z₃) * (z - z₄)) =
        ((2 * c + 1 : ℝ) : ℂ) * z ^ 2 + ((2 * m : ℝ) : ℂ) * z + 1 := by
      have hid : (z - z₃) * (z - z₄) = z ^ 2 - (z₃ + z₄) * z + z₃ * z₄ := by ring
      rw [hid, hz_sum, hz_prod]
      field_simp [h2c1_c]; ring
    rw [← hfac]
    rcases hz with rfl | rfl <;> simp
  rw [← hz3_norm, ← hz4_norm]
  by_cases h3c : 0 ≤ 3 * c + 1
  · have h2c_pos : 0 < 2 * c + 1 := by linarith
    have hm_le : m ^ 2 ≤ 2 * c + 1 := by linarith
    have hnorm3 : ‖z₃‖ ^ 2 = 1 / (2 * c + 1) :=
      norm_sq_of_quad_pos h2c_pos hm_le (hz_quad z₃ (Set.mem_insert _ _))
    have hnorm4 : ‖z₄‖ ^ 2 = 1 / (2 * c + 1) :=
      norm_sq_of_quad_pos h2c_pos hm_le (hz_quad z₄ (Set.mem_insert_of_mem _ rfl))
    have hge1 : ∀ z : ℂ, ‖z‖ ^ 2 = 1 / (2 * c + 1) → (1 ≤ ‖z‖ ↔ c ≤ 0) := fun z hz ↦ by
      have hsq : 1 ≤ ‖z‖ ↔ 1 ≤ ‖z‖ ^ 2 :=
        ⟨fun h ↦ by nlinarith [norm_nonneg z], fun h ↦ by nlinarith [norm_nonneg z]⟩
      rw [hsq, hz, le_div_iff₀ h2c_pos]
      constructor <;> intro h <;> linarith
    rw [hge1 z₃ hnorm3, hge1 z₄ hnorm4, and_self]
    exact ⟨fun hc0 ↦ mul_nonpos_of_nonneg_of_nonpos h2c_pos.le hc0,
      fun hmul ↦ nonpos_of_mul_nonpos_right hmul h2c_pos⟩
  · push Not at h3c
    have hm_gt : 2 * c + 1 < m ^ 2 := by linarith
    have him3 : z₃.im = 0 :=
      quad_im_zero_of_disc_pos h2c1_ne hm_gt (hz_quad z₃ (Set.mem_insert _ _))
    have him4 : z₄.im = 0 :=
      quad_im_zero_of_disc_pos h2c1_ne hm_gt (hz_quad z₄ (Set.mem_insert_of_mem _ rfl))
    set x₃ : ℝ := z₃.re; set x₄ : ℝ := z₄.re
    have hz3_eq : z₃ = (x₃ : ℂ) := Complex.ext rfl him3
    have hz4_eq : z₄ = (x₄ : ℂ) := Complex.ext rfl him4
    have hx_sum : x₃ + x₄ = -(2 * m) / (2 * c + 1) := by
      have hs := hz_sum
      rw [hz3_eq, hz4_eq, ← Complex.ofReal_add] at hs
      have hhs : -((2 * m : ℝ) : ℂ) / ((2 * c + 1 : ℝ) : ℂ) =
          ((-(2 * m) / (2 * c + 1) : ℝ) : ℂ) := by push_cast; rfl
      exact Complex.ofReal_injective (hs.trans hhs)
    have hx_prod : x₃ * x₄ = 1 / (2 * c + 1) := by
      have hp := hz_prod
      rw [hz3_eq, hz4_eq, ← Complex.ofReal_mul] at hp
      have hhp : (1 : ℂ) / ((2 * c + 1 : ℝ) : ℂ) = ((1 / (2 * c + 1) : ℝ) : ℂ) := by
        push_cast; rfl
      exact Complex.ofReal_injective (hp.trans hhp)
    have hprod_1x : (1 - x₃ ^ 2) * (1 - x₄ ^ 2) = 2 * (c + 1) / (2 * c + 1) := by
      calc (1 - x₃ ^ 2) * (1 - x₄ ^ 2)
          = 1 - ((x₃ + x₄) ^ 2 - 2 * (x₃ * x₄)) + (x₃ * x₄) ^ 2 := by ring
        _ = 1 - ((-(2 * m) / (2 * c + 1)) ^ 2 - 2 * (1 / (2 * c + 1))) +
              (1 / (2 * c + 1)) ^ 2 := by rw [hx_sum, hx_prod]
        _ = ((2 * c + 1) ^ 2 + 2 * (2 * c + 1) + 1 - 2 * (2 * m ^ 2)) / (2 * c + 1) ^ 2 := by
            field_simp [h2c1_ne]; ring
        _ = 2 * (c + 1) * (2 * c + 1) / (2 * c + 1) ^ 2 := by rw [hm2]; ring
        _ = 2 * (c + 1) / (2 * c + 1) := by field_simp [h2c1_ne]
    have hsum_1x : (1 - x₃ ^ 2) + (1 - x₄ ^ 2) =
        2 * (4 * c + 1) * (c + 1) / (2 * c + 1) ^ 2 := by
      calc (1 - x₃ ^ 2) + (1 - x₄ ^ 2)
          = 2 - (x₃ + x₄) ^ 2 + 2 * (x₃ * x₄) := by ring
        _ = 2 - (-(2 * m) / (2 * c + 1)) ^ 2 + 2 * (1 / (2 * c + 1)) := by rw [hx_sum, hx_prod]
        _ = (2 * (2 * c + 1) ^ 2 - 2 * (2 * m ^ 2) + 2 * (2 * c + 1)) / (2 * c + 1) ^ 2 := by
            field_simp [h2c1_ne]
        _ = 2 * (4 * c + 1) * (c + 1) / (2 * c + 1) ^ 2 := by rw [hm2]; ring
    have hn3 : ‖z₃‖ = |x₃| := by rw [hz3_eq, Complex.norm_real, Real.norm_eq_abs]
    have hn4 : ‖z₄‖ = |x₄| := by rw [hz4_eq, Complex.norm_real, Real.norm_eq_abs]
    rw [hn3, hn4]
    rcases lt_or_gt_of_ne h2c1_ne with h2c_neg | h2c_pos
    · have hprod_neg : (1 - x₃ ^ 2) * (1 - x₄ ^ 2) < 0 := by
        rw [hprod_1x]; exact div_neg_of_pos_of_neg (by linarith) h2c_neg
      have hmul_pos : 0 < (2 * c + 1) * c := mul_pos_of_neg_of_neg h2c_neg (by linarith)
      refine ⟨fun ⟨h3, h4⟩ ↦ ?_, fun hle ↦ absurd hmul_pos (not_lt.mpr hle)⟩
      have hx3_sq : 1 ≤ x₃ ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg x₃]
      have hx4_sq : 1 ≤ x₄ ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg x₄]
      linarith [mul_nonneg_of_nonpos_of_nonpos (show 1 - x₃ ^ 2 ≤ 0 by linarith)
        (show 1 - x₄ ^ 2 ≤ 0 by linarith)]
    · have hprod_pos : 0 < (1 - x₃ ^ 2) * (1 - x₄ ^ 2) := by
        rw [hprod_1x]; exact div_pos (by linarith) h2c_pos
      have hsum_neg : (1 - x₃ ^ 2) + (1 - x₄ ^ 2) < 0 := by
        rw [hsum_1x]
        exact div_neg_of_neg_of_pos (by nlinarith only [h3c, hc1_pos]) (sq_pos_of_pos h2c_pos)
      have hx3_gt : 1 < x₃ ^ 2 := by
        by_contra hlt
        have hle : x₃ ^ 2 ≤ 1 := not_lt.mp hlt
        have h1 : 0 ≤ 1 - x₃ ^ 2 := by linarith
        have h2 : 0 ≤ 1 - x₄ ^ 2 := by nlinarith only [h1, hprod_pos, hsum_neg]
        linarith
      have hx4_gt : 1 < x₄ ^ 2 := by
        by_contra hlt
        have hle : x₄ ^ 2 ≤ 1 := not_lt.mp hlt
        have h1 : 0 ≤ 1 - x₄ ^ 2 := by linarith
        have h2 : 0 ≤ 1 - x₃ ^ 2 := by nlinarith only [h1, hprod_pos, hsum_neg]
        linarith
      have h3 : 1 ≤ |x₃| := by nlinarith only [sq_abs x₃, abs_nonneg x₃, hx3_gt]
      have h4 : 1 ≤ |x₄| := by nlinarith only [sq_abs x₄, abs_nonneg x₄, hx4_gt]
      have hmul_le : (2 * c + 1) * c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h2c_pos.le (by linarith)
      exact ⟨fun _ ↦ hmul_le, fun _ ↦ ⟨h3, h4⟩⟩

/-- For `θ ∈ [0, 2π]`, `(2 * Real.cos θ + 1) * Real.cos θ ≤ 0` holds if and only if
`θ ∈ [π/2, 2π/3] ∪ [4π/3, 3π/2]`. -/
theorem case43_angle_ineq_iff {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ2pi : θ ≤ 2 * Real.pi) :
    (2 * Real.cos θ + 1) * Real.cos θ ≤ 0 ↔
      (Real.pi / 2 ≤ θ ∧ θ ≤ 2 * Real.pi / 3) ∨
        (4 * Real.pi / 3 ≤ θ ∧ θ ≤ 3 * Real.pi / 2) := by
  have hcos_iff : (2 * Real.cos θ + 1) * Real.cos θ ≤ 0 ↔ -1 / 2 ≤ Real.cos θ ∧ Real.cos θ ≤ 0 := by
    constructor
    · intro h
      by_contra hnot
      rw [not_and_or, not_le, not_le] at hnot
      rcases hnot with hc_lt | hc_gt
      · have hpos : 0 < (2 * Real.cos θ + 1) * Real.cos θ := by nlinarith
        linarith
      · have hpos : 0 < (2 * Real.cos θ + 1) * Real.cos θ := by nlinarith
        linarith
    · rintro ⟨h1, h2⟩
      nlinarith
  rw [hcos_iff]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi2 : Real.pi / 2 ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
  have h2pi3 : 2 * Real.pi / 3 ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
  rcases le_total θ Real.pi with hle | hge
  · have hθ : θ ∈ Set.Icc 0 Real.pi := ⟨hθ0, hle⟩
    have hc0 : Real.cos θ ≤ 0 ↔ Real.pi / 2 ≤ θ := by
      simpa [Real.cos_pi_div_two] using Real.strictAntiOn_cos.le_iff_ge hθ hpi2
    have hc1 : -1 / 2 ≤ Real.cos θ ↔ θ ≤ 2 * Real.pi / 3 := by
      simpa [cos_two_pi_div_three_43] using Real.strictAntiOn_cos.le_iff_ge h2pi3 hθ
    rw [hc1, hc0, and_comm]
    exact ⟨fun h ↦ Or.inl h, fun h ↦ h.elim id fun h' ↦ by linarith⟩
  · have hψ : 2 * Real.pi - θ ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
    have hc0 : Real.cos θ ≤ 0 ↔ θ ≤ 3 * Real.pi / 2 := by
      rw [← Real.cos_two_pi_sub θ]
      have h := Real.strictAntiOn_cos.le_iff_ge hψ hpi2
      rw [Real.cos_pi_div_two] at h
      constructor
      · intro h'; linarith [h.mp h']
      · intro h'; exact h.mpr (by linarith)
    have hc1 : -1 / 2 ≤ Real.cos θ ↔ 4 * Real.pi / 3 ≤ θ := by
      rw [← Real.cos_two_pi_sub θ]
      have h := Real.strictAntiOn_cos.le_iff_ge h2pi3 hψ
      rw [cos_two_pi_div_three_43] at h
      constructor
      · intro h'; linarith [h.mp h']
      · intro h'; exact h.mpr (by linarith)
    rw [hc1, hc0]
    exact ⟨fun h ↦ Or.inr h, fun h ↦ h.elim (fun h' ↦ by linarith) id⟩

end OmegaAndModulus

end Papers.arxiv_1910_00278

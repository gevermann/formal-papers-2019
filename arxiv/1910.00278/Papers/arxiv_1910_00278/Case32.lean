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

import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic

/-!
# Section 4 `(3, 2)` Case for `arXiv:1910.00278`

This module formalizes the complete `(k, l) = (3, 2)` theorem from Section 4 of Innocent
Ndikubwayo's *Around a Conjecture of K. Tran* (`arXiv:1910.00278v1`) together with the repaired
root-quotient lemma and density theorem on `Gamma32`, proved unconditionally under standard Lean
axioms:

1. **Möbius inversion and reality of `ratio32` on `Gamma32`**: invariance of
   `Gamma32 = C1 ∪ C2 ∪ C3` under `z ↦ z⁻¹` (`inv_mem_C1_of_mem_C1`, `inv_mem_C3_of_mem_C2`,
   `inv_mem_C2_of_mem_C3`, `inv_mem_Gamma32_iff`), reality `(ratio32 q).im = 0` on each arc
   (`ratio32_im_eq_zero_of_mem_C1`, `ratio32_im_eq_zero_of_mem_C2`, `ratio32_im_eq_zero_of_mem_C3`,
   `ratio32_im_eq_zero_of_mem_Gamma32`), and nonnegativity, monotonicity, and range `[0, ∞)` of the
   trigonometric parameterization `trig32` on `[2π/3, 4π/3]`.
2. **Exact IVT root-counting for `H32` and the `(3, 2)` main theorem**: closed-form trigonometric
   formula for `R^n * threeTermRecSeq 1 w 3 2 n` when `w^3 = trig32 (2 * φ)`, strict sign
   alternation at `φ_k = k * π / (n + 2)`, full complex root positivity `H32_root_mem_Ioi` and
   `H32_complex_root_eq_ofReal_trig32` matching `natDegree`, and the `(3, 2)` main theorems
   `thm_32_of_ne_one`, `thm_32`, `ndikubwayoSignConjectureAt_three_two`, and
   `shapiroThreeTermConjectureAt_three_two`.
3. **Repaired quotient lemma and density on `Gamma32`**: explicit cubic factorization proving
   `lemma_kab1_repaired` (with `3 ≤ n`, `ξ₂, ξ₃ ≠ 0, 1`, `ξ₂ ≠ ξ₃`) and density
   `lemma_kab1_dense` across all three arcs `C1`, `C2`, and `C3`.

## Main declarations

* `inv_mem_C1_of_mem_C1`, `inv_mem_C3_of_mem_C2`, `inv_mem_C2_of_mem_C3`, `inv_mem_Gamma32_iff`.
* `ratio32_im_eq_zero_of_mem_C1`, `ratio32_im_eq_zero_of_mem_C2`, `ratio32_im_eq_zero_of_mem_C3`,
  `ratio32_im_eq_zero_of_mem_Gamma32`.
* `trig32_nonneg_of_mem_Icc`, `trig32_eq_of_cos`, `trig32_strictMonoOn`, `trig32_strictAntiOn`,
  `trig32_two_mul_strictMonoOn`, `trig32_image_Ioo_left`, `trig32_image_Ioo_right`,
  `trig32_two_mul_image_Ioo`, `trig32_image_Icc`, `ratio32_image_Omega32`.
* `H32_eval_trig32_sample_sign`, `H32_root_mem_Ioi`, `H32_real_root_pos`,
  `H32_complex_root_eq_ofReal_trig32`.
* `thm_32_of_ne_one`, `thm_32`, `ndikubwayoSignConjectureAt_three_two`,
  `shapiroThreeTermConjectureAt_three_two`.
* `lemma_kab1_repaired`, `lemma_kab1_dense`.

## Source correspondence

- `After_Review-6-clean.tex` (`arXiv:1910.00278v1`), Section 4:
  - Möbius inversion & reality on `Gamma`: `inv_mem_Gamma32_iff`,
    `ratio32_im_eq_zero_of_mem_Gamma32`, `trig32_nonneg_of_mem_Icc`, `ratio32_image_Omega32`.
  - Theorem 8 (`(k, l) = (3, 2)`): `thm_32_of_ne_one`, `thm_32`,
    `ndikubwayoSignConjectureAt_three_two`, `shapiroThreeTermConjectureAt_three_two`.
  - Lemma 7 (repaired for `n ≥ 3`, `ξ₂, ξ₃ ≠ 1`, `ξ₂ ≠ ξ₃`):
    `lemma_kab1_repaired`, `lemma_kab1_dense`.

## Formalization notes

See `README.md` (`## Formalization Notes`) and `Errata.lean` for the `n = 1` Frobenius gap in
Theorem 8 and the `n = 2`, `ξ₂ = 1`, `ξ₃ = 1`, `ξ₂ = ξ₃` hypotheses required in Lemma 7.
-/

public section

namespace Papers.arxiv_1910_00278

open Polynomial

/-! ### Part 1: Möbius Inversion, Reality of `ratio32` on `Gamma32`, and `trig32` -/

section MobiusAndTrig

/-- The arc `C1` is preserved by complex inversion `z ↦ z⁻¹`. -/
theorem inv_mem_C1_of_mem_C1 {z : ℂ} (hz : z ∈ C1) : z⁻¹ ∈ C1 := by
  rw [mem_C1_iff] at hz ⊢
  have hnsq : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hz.1, one_pow]
  refine ⟨by rw [norm_inv, hz.1, inv_one], ?_⟩
  rw [Complex.inv_re, hnsq, div_one]; exact hz.2

/-- Every nonzero point of `C2` is mapped by `z ↦ z⁻¹` into `C3`. -/
theorem inv_mem_C3_of_mem_C2 {z : ℂ} (hz : z ∈ C2) (hz0 : z ≠ 0) : z⁻¹ ∈ C3 := by
  obtain ⟨hcircle, hre_ge⟩ := mem_C2_iff_coords.mp hz
  have hnsq_eq : Complex.normSq z = -2 * z.re := by rw [Complex.normSq_apply, ← sq, ← sq]; linarith
  have hre_neg : z.re < 0 := by have := Complex.normSq_pos.mpr hz0; linarith
  refine mem_C3_iff.mpr ⟨by rw [Complex.inv_re, hnsq_eq]; field_simp [hre_neg.ne], ?_⟩
  have him_sq : (Real.sqrt 3 / 2) ^ 2 ≤ (z⁻¹.im) ^ 2 := by
    rw [Complex.inv_im, hnsq_eq, div_pow, Real.sq_sqrt (by norm_num)]
    have hzim : z.im ^ 2 = -2 * z.re - z.re ^ 2 := by linarith
    have hnum : 0 ≤ (-z.im) ^ 2 - (3 / 4) * (-2 * z.re) ^ 2 := by rw [neg_sq, hzim]; nlinarith
    rw [div_pow, le_div_iff₀ (sq_pos_of_ne_zero (by linarith))]; linarith
  exact (sq_le_sq₀ (by positivity) (abs_nonneg _)).mp (by simpa [sq_abs] using him_sq)

/-- Every point of `C3` is mapped by `z ↦ z⁻¹` into `C2`. -/
theorem inv_mem_C2_of_mem_C3 {z : ℂ} (hz : z ∈ C3) : z⁻¹ ∈ C2 := by
  obtain ⟨hre, him⟩ := mem_C3_iff.mp hz
  have him_sq : 3 / 4 ≤ z.im ^ 2 := by
    have hsq := (sq_le_sq₀ (by positivity) (abs_nonneg z.im)).mpr him
    rw [div_pow, Real.sq_sqrt (by norm_num), sq_abs] at hsq; linarith
  have hnsq_eq : Complex.normSq z = 1 / 4 + z.im ^ 2 := by
    rw [Complex.normSq_apply, hre, ← sq]; ring
  refine mem_C2_iff_coords.mpr ⟨?_, ?_⟩
  · rw [Complex.inv_re, Complex.inv_im, hre, hnsq_eq]
    field_simp [(by linarith : 1 / 4 + z.im ^ 2 ≠ 0)]; ring
  · rw [Complex.inv_re, hre]; exact (le_div_iff₀ (by linarith)).mpr (by nlinarith)

/-- The curve `Gamma32` is invariant under complex inversion `z ↦ z⁻¹`. -/
theorem inv_mem_Gamma32_iff {z : ℂ} : z⁻¹ ∈ Gamma32 ↔ z ∈ Gamma32 := by
  have hfwd : ∀ w : ℂ, w ∈ Gamma32 → w⁻¹ ∈ Gamma32 := fun w hw ↦ by
    rw [mem_Gamma32_iff] at hw ⊢
    rcases hw with hw1 | hw2 | hw3
    · exact Or.inl (inv_mem_C1_of_mem_C1 hw1)
    · by_cases hw0 : w = 0
      · rw [hw0, inv_zero]; exact Or.inr (Or.inl (hw0 ▸ hw2))
      · exact Or.inr (Or.inr (inv_mem_C3_of_mem_C2 hw2 hw0))
    · exact Or.inr (Or.inl (inv_mem_C2_of_mem_C3 hw3))
  exact ⟨fun h ↦ by simpa using hfwd z⁻¹ h, hfwd z⟩

/-- On `C1`, `ratio32 q` is real-valued. -/
theorem ratio32_im_eq_zero_of_mem_C1 {q : ℂ} (hq : q ∈ C1) : (ratio32 q).im = 0 := by
  rw [mem_C1_iff] at hq
  have hq0 : q ≠ 0 := norm_ne_zero_iff.mp (by rw [hq.1]; exact one_ne_zero)
  have hq_star : starRingEnd ℂ q = q⁻¹ := by
    rw [← Complex.star_def, Complex.inv_def, Complex.normSq_eq_norm_sq, hq.1]; simp
  have hconj : starRingEnd ℂ (ratio32 q) = ratio32 q := by
    rw [ratio32_def, map_div₀, map_neg, map_pow, map_add, map_add, map_one, map_pow,
      map_mul, map_pow, map_pow, map_add, map_one, hq_star]
    rw [show -(1 + q⁻¹ + (q⁻¹) ^ 2) ^ 3 = (-(1 + q + q ^ 2) ^ 3) / q ^ 6 by field_simp [hq0]; ring,
      show (q⁻¹) ^ 2 * (1 + q⁻¹) ^ 2 = (q ^ 2 * (1 + q) ^ 2) / q ^ 6 by field_simp [hq0]; ring]
    exact div_div_div_cancel_right₀ (pow_ne_zero 6 hq0) _ _
  exact Complex.conj_eq_iff_im.mp hconj

/-- On `C2`, `ratio32 q` is real-valued. -/
theorem ratio32_im_eq_zero_of_mem_C2 {q : ℂ} (hq : q ∈ C2) : (ratio32 q).im = 0 := by
  rw [mem_C2_iff] at hq
  have h1q : 1 + q ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
    linarith [hq.2]
  have hq_star : starRingEnd ℂ q = -q / (1 + q) := by
    have hmul : (1 + q) * starRingEnd ℂ (1 + q) = 1 := by
      have hsq : ((‖1 + q‖ : ℝ) : ℂ) ^ 2 = 1 := by rw [add_comm 1 q, hq.1]; norm_num
      rwa [← Complex.mul_conj'] at hsq
    have h1q_star : starRingEnd ℂ (1 + q) = 1 / (1 + q) := eq_one_div_of_mul_eq_one_right hmul
    rw [map_add, map_one] at h1q_star
    calc starRingEnd ℂ q = (1 + starRingEnd ℂ q) - 1 := by ring
      _ = 1 / (1 + q) - 1 := by rw [h1q_star]
      _ = -q / (1 + q) := by field_simp [h1q]; ring
  have hconj : starRingEnd ℂ (ratio32 q) = ratio32 q := by
    rw [ratio32_def, map_div₀, map_neg, map_pow, map_add, map_add, map_one, map_pow,
      map_mul, map_pow, map_pow, map_add, map_one, hq_star]
    have hnum : -(1 + -q / (1 + q) + (-q / (1 + q)) ^ 2) ^ 3 =
        (-(1 + q + q ^ 2) ^ 3) / (1 + q) ^ 6 := by field_simp [h1q]; ring
    have hden : (-q / (1 + q)) ^ 2 * (1 + -q / (1 + q)) ^ 2 =
        (q ^ 2 * (1 + q) ^ 2) / (1 + q) ^ 6 := by field_simp [h1q]; ring
    rw [hnum, hden]
    exact div_div_div_cancel_right₀ (pow_ne_zero 6 h1q) _ _
  exact Complex.conj_eq_iff_im.mp hconj

/-- On `C3`, `ratio32 q` is real-valued. -/
theorem ratio32_im_eq_zero_of_mem_C3 {q : ℂ} (hq : q ∈ C3) : (ratio32 q).im = 0 := by
  rw [mem_C3_iff] at hq
  have hq_star : starRingEnd ℂ q = -1 - q := by
    apply Complex.ext
    · simp [hq.1]; ring
    · simp
  have hconj : starRingEnd ℂ (ratio32 q) = ratio32 q := by
    rw [ratio32_def, map_div₀, map_neg, map_pow, map_add, map_add, map_one, map_pow,
      map_mul, map_pow, map_pow, map_add, map_one, hq_star]
    congr 1 <;> ring
  exact Complex.conj_eq_iff_im.mp hconj

/-- On `Gamma32`, `ratio32 q` is real-valued. -/
theorem ratio32_im_eq_zero_of_mem_Gamma32 {q : ℂ} (hq : q ∈ Gamma32) : (ratio32 q).im = 0 := by
  rw [mem_Gamma32_iff] at hq
  rcases hq with h1 | h2 | h3
  · exact ratio32_im_eq_zero_of_mem_C1 h1
  · exact ratio32_im_eq_zero_of_mem_C2 h2
  · exact ratio32_im_eq_zero_of_mem_C3 h3

private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_three]; ring

private lemma cos_four_pi_div_three : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
  rw [show 4 * Real.pi / 3 = 2 * Real.pi - 2 * Real.pi / 3 by ring,
    Real.cos_two_pi_sub, cos_two_pi_div_three]

private lemma cos_bounds_of_mem_Icc {θ : ℝ}
    (hθ : θ ∈ Set.Icc (2 * Real.pi / 3) (4 * Real.pi / 3)) :
    -1 ≤ Real.cos θ ∧ Real.cos θ ≤ -1 / 2 := by
  refine ⟨Real.neg_one_le_cos θ, ?_⟩
  have h1 : 2 * Real.pi / 3 ∈ Set.Icc 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
  rcases le_total θ Real.pi with hle | hge
  · simpa [cos_two_pi_div_three] using Real.strictAntiOn_cos.antitoneOn h1
      ⟨by linarith [hθ.1, Real.pi_pos], hle⟩ hθ.1
  · have hsub : 2 * Real.pi - θ ∈ Set.Icc 0 Real.pi :=
      ⟨by linarith [hθ.2, Real.pi_pos], by linarith [hge]⟩
    have := Real.strictAntiOn_cos.antitoneOn h1 hsub (by linarith [hθ.2])
    rwa [Real.cos_two_pi_sub, cos_two_pi_div_three] at this

/-- On `[2π/3, 4π/3]`, `trig32 θ` is nonnegative. -/
theorem trig32_nonneg_of_mem_Icc {θ : ℝ}
    (hθ : θ ∈ Set.Icc (2 * Real.pi / 3) (4 * Real.pi / 3)) : 0 ≤ trig32 θ := by
  obtain ⟨hlow, hhigh⟩ := cos_bounds_of_mem_Icc hθ
  rw [trig32_def]
  have hcube : (2 * Real.cos θ + 1) ^ 3 ≤ 0 := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)
  exact div_nonneg (by linarith) (by linarith)

/-- Half-angle cosine identity for `trig32 (2 * φ)`. -/
theorem trig32_eq_of_cos (φ : ℝ) :
    trig32 (2 * φ) = -(4 * Real.cos φ ^ 2 - 1) ^ 3 / (4 * Real.cos φ ^ 2) := by
  rw [trig32_def, Real.cos_two_mul]; congr 1 <;> ring

/-- Endpoint value `trig32 (2 * π / 3) = 0`. -/
theorem trig32_two_mul_pi_div_three : trig32 (2 * Real.pi / 3) = 0 := by
  rw [trig32_def, cos_two_pi_div_three]; norm_num

/-- Endpoint value `trig32 (4 * π / 3) = 0`. -/
theorem trig32_four_mul_pi_div_three : trig32 (4 * Real.pi / 3) = 0 := by
  rw [trig32_def, cos_four_pi_div_three]; norm_num

/-- Reflection symmetry `trig32 (2 * π - θ) = trig32 θ`. -/
theorem trig32_two_mul_sub_eq (θ : ℝ) : trig32 (2 * Real.pi - θ) = trig32 θ := by
  simp only [trig32_def, Real.cos_two_pi_sub]

/-- `trig32` is strictly increasing on `[2π/3, π)`. -/
theorem trig32_strictMonoOn :
    StrictMonoOn trig32 (Set.Ico (2 * Real.pi / 3) Real.pi) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hlt
  have h1_Icc : θ₁ ∈ Set.Icc 0 Real.pi := ⟨by linarith [hθ₁.1, Real.pi_pos], hθ₁.2.le⟩
  have h2_Icc : θ₂ ∈ Set.Icc 0 Real.pi := ⟨by linarith [hθ₂.1, Real.pi_pos], hθ₂.2.le⟩
  have hcos_lt : Real.cos θ₂ < Real.cos θ₁ := Real.strictAntiOn_cos h1_Icc h2_Icc hlt
  have hcos₁_ub : Real.cos θ₁ ≤ -1 / 2 :=
    (cos_bounds_of_mem_Icc ⟨hθ₁.1, hθ₁.2.le.trans (by linarith [Real.pi_pos])⟩).2
  have hcos₂_lb : -1 < Real.cos θ₂ := by
    simpa [Real.cos_pi] using Real.strictAntiOn_cos h2_Icc ⟨Real.pi_pos.le, le_rfl⟩ hθ₂.2
  set y₁ : ℝ := -(2 * Real.cos θ₁ + 1); set y₂ : ℝ := -(2 * Real.cos θ₂ + 1)
  have hy₁0 : 0 ≤ y₁ := by dsimp [y₁]; linarith
  have hy₁₂ : y₁ < y₂ := by dsimp [y₁, y₂]; linarith
  have hy₂1 : y₂ < 1 := by dsimp [y₂]; linarith
  have htrig1 : trig32 θ₁ = y₁ ^ 3 / (1 - y₁) := by rw [trig32_def]; dsimp [y₁]; congr 1 <;> ring
  have htrig2 : trig32 θ₂ = y₂ ^ 3 / (1 - y₂) := by rw [trig32_def]; dsimp [y₂]; congr 1 <;> ring
  rw [htrig1, htrig2, div_lt_div_iff₀ (by linarith) (by linarith)]
  have hpow : y₁ ^ 3 < y₂ ^ 3 := pow_lt_pow_left₀ hy₁₂ hy₁0 (by norm_num)
  have hy₂_pos : 0 < y₂ ^ 3 := pow_pos (by linarith) 3
  nlinarith

/-- `trig32` is strictly decreasing on `(π, 4π/3]`. -/
theorem trig32_strictAntiOn :
    StrictAntiOn trig32 (Set.Ioc Real.pi (4 * Real.pi / 3)) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hlt
  rw [← trig32_two_mul_sub_eq θ₁, ← trig32_two_mul_sub_eq θ₂]
  exact trig32_strictMonoOn ⟨by linarith [hθ₂.2], by linarith [hθ₂.1]⟩
    ⟨by linarith [hθ₁.2], by linarith [hθ₁.1]⟩ (by linarith)

/-- `φ ↦ trig32 (2 * φ)` is strictly increasing on `[π/3, π/2)`. -/
theorem trig32_two_mul_strictMonoOn :
    StrictMonoOn (fun φ ↦ trig32 (2 * φ)) (Set.Ico (Real.pi / 3) (Real.pi / 2)) := by
  intro φ₁ hφ₁ φ₂ hφ₂ hlt
  exact trig32_strictMonoOn ⟨by linarith [hφ₁.1], by linarith [hφ₁.2]⟩
    ⟨by linarith [hφ₂.1], by linarith [hφ₂.2]⟩ (by linarith)

/-- `trig32` maps `(2π/3, π)` onto `(0, ∞)`. -/
theorem trig32_image_Ioo_left : trig32 '' Set.Ioo (2 * Real.pi / 3) Real.pi = Set.Ioi 0 := by
  ext u
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    have hgt := trig32_strictMonoOn ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hθ.1.le, hθ.2⟩ hθ.1
    simpa [trig32_two_mul_pi_div_three] using hgt
  · intro hu
    rw [Set.mem_Ioi] at hu
    let δ : ℝ := min (1 / 4) (1 / (16 * u))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ_le : δ ≤ 1 / 4 := min_le_left _ _
    have hδ_u : δ ≤ 1 / (16 * u) := min_le_right _ _
    let θ₁ : ℝ := Real.arccos (-1 + δ)
    have hθ₁_gt : 2 * Real.pi / 3 < θ₁ := by
      have ha12 : Real.arccos (-1 / 2 : ℝ) = 2 * Real.pi / 3 := by
        rw [← cos_two_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
      linarith [Real.strictAntiOn_arccos ⟨by linarith, by linarith⟩
        (by norm_num : (-1 / 2 : ℝ) ∈ Set.Icc (-1 : ℝ) 1) (by linarith : -1 + δ < -1 / 2)]
    have hθ₁_lt : θ₁ < Real.pi := by
      have hlt := Real.strictAntiOn_arccos (by norm_num : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1)
        ⟨by linarith, by linarith⟩ (by linarith : -1 < -1 + δ)
      rwa [Real.arccos_neg_one] at hlt
    have htrig_θ₁ : u ≤ trig32 θ₁ := by
      rw [trig32_def, Real.cos_arccos (by linarith) (by linarith)]
      have hnum : (1 / 2 : ℝ) ^ 3 ≤ (1 - 2 * δ) ^ 3 :=
        pow_le_pow_left₀ (by norm_num) (by linarith) 3
      have hrewrite : -(2 * (-1 + δ) + 1) ^ 3 / (2 * (-1 + δ) + 2) =
          (1 - 2 * δ) ^ 3 / (2 * δ) := by congr 1 <;> ring
      rw [hrewrite, le_div_iff₀ (by linarith)]
      have h16 : u * (2 * δ) ≤ 1 / 8 := by
        calc u * (2 * δ) ≤ u * (2 * (1 / (16 * u))) := by gcongr
          _ = 1 / 8 := by field_simp [hu.ne']; norm_num
      linarith [show (1 / 2 : ℝ) ^ 3 = 1 / 8 by norm_num]
    have hcont : ContinuousOn trig32 (Set.Icc (2 * Real.pi / 3) θ₁) := by
      rw [show trig32 = fun θ ↦ -(2 * Real.cos θ + 1) ^ 3 / (2 * Real.cos θ + 2) from
        funext trig32_def]
      refine ContinuousOn.div (by fun_prop) (by fun_prop) fun θ hθ ↦ ?_
      have hθ_lt : θ < Real.pi := hθ.2.trans_lt hθ₁_lt
      have hcos_gt : -1 < Real.cos θ := by
        simpa [Real.cos_pi] using Real.strictAntiOn_cos
          ⟨by linarith [hθ.1, Real.pi_pos], hθ_lt.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hθ_lt
      linarith
    obtain ⟨θ, hθ_mem, hθ_eq⟩ := intermediate_value_Icc hθ₁_gt.le hcont
      (by rw [trig32_two_mul_pi_div_three]; exact ⟨hu.le, htrig_θ₁⟩)
    have hθ_ne : θ ≠ 2 * Real.pi / 3 := fun heq ↦ by
      rw [heq, trig32_two_mul_pi_div_three] at hθ_eq; linarith
    exact ⟨θ, ⟨lt_of_le_of_ne hθ_mem.1 hθ_ne.symm, hθ_mem.2.trans_lt hθ₁_lt⟩, hθ_eq⟩

/-- `trig32` maps `(π, 4π/3)` onto `(0, ∞)`. -/
theorem trig32_image_Ioo_right : trig32 '' Set.Ioo Real.pi (4 * Real.pi / 3) = Set.Ioi 0 := by
  rw [← trig32_image_Ioo_left]
  ext u
  exact ⟨fun ⟨θ, hθ, h⟩ ↦ ⟨2 * Real.pi - θ, ⟨by linarith [hθ.2], by linarith [hθ.1]⟩,
      by rw [trig32_two_mul_sub_eq, h]⟩,
    fun ⟨θ, hθ, h⟩ ↦ ⟨2 * Real.pi - θ, ⟨by linarith [hθ.2], by linarith [hθ.1]⟩,
      by rw [trig32_two_mul_sub_eq, h]⟩⟩

/-- `φ ↦ trig32 (2 * φ)` maps `(π/3, π/2)` onto `(0, ∞)`. -/
theorem trig32_two_mul_image_Ioo :
    (fun φ ↦ trig32 (2 * φ)) '' Set.Ioo (Real.pi / 3) (Real.pi / 2) = Set.Ioi 0 := by
  ext u; rw [← trig32_image_Ioo_left]
  exact ⟨fun ⟨φ, hφ, h⟩ ↦ ⟨2 * φ, ⟨by linarith [hφ.1], by linarith [hφ.2]⟩, h⟩,
    fun ⟨θ, hθ, h⟩ ↦ ⟨θ / 2, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, by simpa [mul_div_cancel₀]⟩⟩

/-- `trig32` maps `[2π/3, 4π/3]` onto `[0, ∞)`. -/
theorem trig32_image_Icc : trig32 '' Set.Icc (2 * Real.pi / 3) (4 * Real.pi / 3) = Set.Ici 0 := by
  ext u
  constructor
  · rintro ⟨θ, hθ, rfl⟩; exact trig32_nonneg_of_mem_Icc hθ
  · intro hu
    rcases eq_or_lt_of_le (Set.mem_Ici.mp hu) with rfl | hpos
    · exact ⟨2 * Real.pi / 3, ⟨le_rfl, by linarith [Real.pi_pos]⟩, trig32_two_mul_pi_div_three⟩
    · have hu_mem : u ∈ trig32 '' Set.Ioo (2 * Real.pi / 3) Real.pi := by
        rwa [trig32_image_Ioo_left]
      rcases hu_mem with ⟨θ, hθ, rfl⟩
      exact ⟨θ, ⟨hθ.1.le, hθ.2.le.trans (by linarith [Real.pi_pos])⟩, rfl⟩

/-- `ratio32` maps the punctured arc `Omega32 \ {-1}` (excluding the pole `q = -1`) onto the
nonnegative real axis `Complex.ofReal '' Set.Ici 0`. -/
theorem ratio32_image_Omega32 :
    ratio32 '' (Omega32 \ {-1}) = Complex.ofReal '' Set.Ici 0 := by
  ext w
  constructor
  · rintro ⟨q, ⟨hq, hq_ne⟩, rfl⟩
    obtain ⟨θ, hθ1, hθ2, rfl⟩ := mem_Omega32_iff.mp hq
    have hcos : 2 * Real.cos θ + 2 ≠ 0 := by
      intro h0
      have hcos1 : Real.cos θ = -1 := by linarith
      have hθ_pi : θ = Real.pi := by
        rcases le_total θ Real.pi with hle | hge
        · have := Real.arccos_cos (by linarith [Real.pi_pos]) hle
          rw [hcos1, Real.arccos_neg_one] at this; exact this.symm
        · have := Real.arccos_cos (by linarith [Real.pi_pos])
            (by linarith : 2 * Real.pi - θ ≤ Real.pi)
          rw [Real.cos_two_pi_sub, hcos1, Real.arccos_neg_one] at this; linarith
      subst hθ_pi
      exact hq_ne (by rw [Set.mem_singleton_iff, mul_comm, Complex.exp_pi_mul_I])
    exact ⟨trig32 θ, trig32_nonneg_of_mem_Icc ⟨hθ1, hθ2⟩, (ratio32_exp_eq_trig32 θ hcos).symm⟩
  · rintro ⟨y, hy, rfl⟩
    rcases eq_or_lt_of_le (Set.mem_Ici.mp hy) with rfl | hpos
    · have hne : 2 * Real.cos (2 * Real.pi / 3) + 2 ≠ 0 := by
        rw [cos_two_pi_div_three]; norm_num
      have hq_ne : Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ)) ≠ -1 := by
        intro h
        have hre := congrArg Complex.re h
        rw [mul_comm, Complex.exp_ofReal_mul_I_re, cos_two_pi_div_three] at hre
        norm_num at hre
      exact ⟨Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ)),
        ⟨mem_Omega32_iff.mpr ⟨2 * Real.pi / 3, le_rfl, by linarith [Real.pi_pos], rfl⟩,
          by simpa [Set.mem_singleton_iff] using hq_ne⟩,
        by rw [ratio32_exp_eq_trig32 _ hne, trig32_two_mul_pi_div_three]⟩
    · have hy_mem : y ∈ trig32 '' Set.Ioo (2 * Real.pi / 3) Real.pi := by
        rwa [trig32_image_Ioo_left]
      obtain ⟨θ, hθ, rfl⟩ := hy_mem
      have hcos_gt : -1 < Real.cos θ := by
        have h1 : θ ∈ Set.Icc 0 Real.pi := ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.le⟩
        have h2 : Real.pi ∈ Set.Icc 0 Real.pi := ⟨Real.pi_pos.le, le_rfl⟩
        simpa [Real.cos_pi] using Real.strictAntiOn_cos h1 h2 hθ.2
      have hcos : 2 * Real.cos θ + 2 ≠ 0 := by linarith
      have hq_ne : Complex.exp (Complex.I * (θ : ℂ)) ≠ -1 := by
        intro h
        have hre := congrArg Complex.re h
        rw [mul_comm, Complex.exp_ofReal_mul_I_re] at hre
        norm_num at hre
        linarith
      exact ⟨Complex.exp (Complex.I * (θ : ℂ)),
        ⟨mem_Omega32_iff.mpr ⟨θ, hθ.1.le, hθ.2.le.trans (by linarith [Real.pi_pos]), rfl⟩,
          by simpa [Set.mem_singleton_iff] using hq_ne⟩,
        ratio32_exp_eq_trig32 θ hcos⟩

end MobiusAndTrig

/-! ### Part 2: Closed-Form Recurrence, IVT Root-Counting for `H32`, and `(3, 2)` Theorem -/

section RootCountingAndMain

private lemma cos_bounds_on_pi_div_three_to_two {φ : ℝ}
    (hφ : φ ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2)) :
    Real.cos φ ∈ Set.Ioo 0 (1 / 2) ∧ 0 < Real.sin φ := by
  have h1 : Real.pi / 3 ∈ Set.Icc 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have h2 : φ ∈ Set.Icc 0 Real.pi :=
    ⟨by linarith [hφ.1, Real.pi_pos], hφ.2.le.trans (by linarith [Real.pi_pos])⟩
  have h3 : Real.pi / 2 ∈ Set.Icc 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hlt1 : Real.cos φ < 1 / 2 := by
    simpa [Real.cos_pi_div_three] using Real.strictAntiOn_cos h1 h2 hφ.1
  have hlt2 : 0 < Real.cos φ := by
    simpa [Real.cos_pi_div_two] using Real.strictAntiOn_cos h2 h3 hφ.2
  have hsin : 0 < Real.sin φ :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hφ.1, Real.pi_pos]) (by linarith [hφ.2, Real.pi_pos])
  exact ⟨⟨hlt2, hlt1⟩, hsin⟩

private lemma rpow_one_div_three_pow_three {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

private lemma sin_add_step (φ : ℝ) (k : ℕ) :
    Real.sin (((k + 2 : ℕ) : ℝ) * φ) - 2 * Real.cos φ * Real.sin (((k + 1 : ℕ) : ℝ) * φ) +
      Real.sin ((k : ℝ) * φ) = 0 := by
  have h1 : ((k + 2 : ℕ) : ℝ) * φ = ((k + 1 : ℕ) : ℝ) * φ + φ := by push_cast; ring
  have h2 : (k : ℝ) * φ = ((k + 1 : ℕ) : ℝ) * φ - φ := by push_cast; ring
  rw [h1, h2, Real.sin_add, Real.sin_sub]; ring

private lemma threeTermRecSeq_one_trig32_closed {φ : ℝ}
    (hφ : φ ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2)) (n : ℕ) :
    let c := Real.cos φ
    let R := (2 * c) ^ (1 / 3 : ℝ)
    let w := (1 - 4 * c ^ 2) / R ^ 2
    let den := 8 * c ^ 2 + 1
    let p0 := (4 * c ^ 2 + 1) / den
    let p1 := -(2 * c) / den
    let q0 := 4 * c ^ 2 / den
    R ^ n * threeTermRecSeq (1 : ℝ) w 3 2 n =
      (p0 * Real.sin (((n + 1 : ℕ) : ℝ) * φ) + p1 * Real.sin ((n : ℝ) * φ)) / Real.sin φ +
        q0 * (-2 * c) ^ n := by
  obtain ⟨⟨hc0, hc12⟩, hsin_pos⟩ := cos_bounds_on_pi_div_three_to_two hφ
  set c : ℝ := Real.cos φ; set R : ℝ := (2 * c) ^ (1 / 3 : ℝ)
  set w : ℝ := (1 - 4 * c ^ 2) / R ^ 2; set den : ℝ := 8 * c ^ 2 + 1
  set p0 : ℝ := (4 * c ^ 2 + 1) / den; set p1 : ℝ := -(2 * c) / den; set q0 : ℝ := 4 * c ^ 2 / den
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (by linarith) _
  have hR3 : R ^ 3 = 2 * c := rpow_one_div_three_pow_three (by linarith)
  have hden_ne : den ≠ 0 := by dsimp [den]; positivity
  have hsin_ne : Real.sin φ ≠ 0 := hsin_pos.ne'
  let U : ℕ → ℝ := fun m ↦ R ^ m * threeTermRecSeq (1 : ℝ) w 3 2 m
  let V : ℕ → ℝ := fun m ↦
    (p0 * Real.sin (((m + 1 : ℕ) : ℝ) * φ) + p1 * Real.sin ((m : ℝ) * φ)) / Real.sin φ +
      q0 * (-2 * c) ^ m
  change U n = V n
  have hU_rec : ∀ m : ℕ, U (m + 3) + (1 - 4 * c ^ 2) * U (m + 1) + 2 * c * U m = 0 := by
    intro m
    have hrec := threeTermRecSeq_add_recurrence (1 : ℝ) w (by decide : 1 ≤ 2) (by decide : 2 ≤ 3) m
    rw [show m + 3 - 2 = m + 1 by omega, one_mul] at hrec
    have hwR : w * R ^ 2 = 1 - 4 * c ^ 2 := by dsimp [w]; field_simp [hR_pos.ne']
    have hp3 : R ^ (m + 3) = R ^ m * R ^ 3 := pow_add R m 3
    have hp1' : R ^ (m + 3) = R ^ (m + 1) * R ^ 2 := by rw [hp3, pow_succ R m]; ring
    have hmul : U (m + 3) + (w * R ^ 2) * U (m + 1) + R ^ 3 * U m = 0 := by
      calc U (m + 3) + (w * R ^ 2) * U (m + 1) + R ^ 3 * U m
          = R ^ (m + 3) * threeTermRecSeq 1 w 3 2 (m + 3) +
              w * (R ^ (m + 1) * R ^ 2) * threeTermRecSeq 1 w 3 2 (m + 1) +
              (R ^ m * R ^ 3) * threeTermRecSeq 1 w 3 2 m := by dsimp [U]; ring
        _ = R ^ (m + 3) * (threeTermRecSeq 1 w 3 2 (m + 3) +
              w * threeTermRecSeq 1 w 3 2 (m + 1) + threeTermRecSeq 1 w 3 2 m) := by
            rw [← hp1', ← hp3]; ring
        _ = 0 := by rw [hrec, mul_zero]
    rwa [hwR, hR3] at hmul
  have hV_rec : ∀ m : ℕ, V (m + 3) + (1 - 4 * c ^ 2) * V (m + 1) + 2 * c * V m = 0 := by
    intro m
    have hlin : ∀ (s : ℕ → ℝ), (∀ k : ℕ, s (k + 2) - 2 * c * s (k + 1) + s k = 0) →
        s (m + 3) + (1 - 4 * c ^ 2) * s (m + 1) + 2 * c * s m = 0 := fun s hs ↦ by
      linear_combination hs (m + 1) + (2 * c) * hs m
    have hs1 : Real.sin (((m + 3 + 1 : ℕ) : ℝ) * φ) +
        (1 - 4 * c ^ 2) * Real.sin (((m + 1 + 1 : ℕ) : ℝ) * φ) +
        2 * c * Real.sin (((m + 1 : ℕ) : ℝ) * φ) = 0 :=
      hlin (fun k ↦ Real.sin (((k + 1 : ℕ) : ℝ) * φ)) fun k ↦ by
        have hs := sin_add_step φ (k + 1)
        rwa [show k + 1 + 2 = (k + 2) + 1 by omega, show k + 1 + 1 = (k + 1) + 1 by omega] at hs
    have hs0 : Real.sin (((m + 3 : ℕ) : ℝ) * φ) +
        (1 - 4 * c ^ 2) * Real.sin (((m + 1 : ℕ) : ℝ) * φ) +
        2 * c * Real.sin ((m : ℝ) * φ) = 0 :=
      hlin (fun k ↦ Real.sin ((k : ℝ) * φ)) (sin_add_step φ)
    have hq : (-2 * c) ^ (m + 3) + (1 - 4 * c ^ 2) * (-2 * c) ^ (m + 1) +
        2 * c * (-2 * c) ^ m = 0 := by rw [pow_add (-2 * c) m 3, pow_succ (-2 * c) m]; ring
    dsimp [V]
    linear_combination (p0 / Real.sin φ) * hs1 + (p1 / Real.sin φ) * hs0 + q0 * hq
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      rcases n with _ | _ | _ | m
      · dsimp [U, V, p0, p1, q0]
        simp only [pow_zero, one_mul, threeTermRecSeq_zero, Nat.cast_one, Nat.cast_zero,
          zero_mul, Real.sin_zero, mul_zero, add_zero, mul_one]
        field_simp [hsin_ne, hden_ne]; dsimp [den]; ring
      · have hP1 : threeTermRecSeq (1 : ℝ) w 3 2 1 = 0 :=
          threeTermRecSeq_one_of_two_le_two_le 1 w (by decide) (by decide)
        have hsin2 : Real.sin (2 * φ) = 2 * c * Real.sin φ := by
          rw [Real.sin_two_mul]; dsimp [c]; ring
        dsimp [U, V, p0, p1, q0]; rw [hP1, mul_zero, hsin2, Nat.cast_one, one_mul, pow_one]
        field_simp [hsin_ne, hden_ne]; ring
      · have hP2 : threeTermRecSeq (1 : ℝ) w 3 2 2 = -w := by
          rw [threeTermRecSeq_of_le_of_lt (by decide : 1 ≤ 2) (le_refl 2) (by decide : 2 < 3),
            Nat.sub_self, threeTermRecSeq_zero, mul_one]
        have hU2 : R ^ 2 * (-w) = 4 * c ^ 2 - 1 := by
          dsimp [w]; field_simp [hR_pos.ne']; ring
        have hsin2 : Real.sin (2 * φ) = 2 * c * Real.sin φ := by
          rw [Real.sin_two_mul]; dsimp [c]; ring
        have hsin3 : Real.sin (3 * φ) = (4 * c ^ 2 - 1) * Real.sin φ := by
          rw [show 3 * φ = 2 * φ + φ by ring, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul]
          dsimp [c]; ring
        dsimp [U, V, p0, p1, q0]; rw [hP2, hU2, hsin2, hsin3]
        field_simp [hsin_ne, hden_ne]; dsimp [den]; ring
      · exact (by linear_combination hU_rec m - hV_rec m - (1 - 4 * c ^ 2) * ih (m + 1) (by omega) -
          2 * c * ih m (by omega) : U (m + 3) = V (m + 3))

private lemma eval_map_ofRealHom (P : ℝ[X]) (r : ℝ) :
    (P.map Complex.ofRealHom).eval (r : ℂ) = ((P.eval r : ℝ) : ℂ) := by
  rw [Polynomial.eval_map]; exact P.eval₂_hom Complex.ofRealHom r

private lemma threeTermRecSeq_one_three_two_real_eq (w : ℝ) {n : ℕ} (hn : n ≠ 1) :
    threeTermRecSeq (1 : ℝ) w 3 2 n = w ^ ((2 * n) % 3) * (H32 n).eval (w ^ 3) := by
  apply Complex.ofReal_injective
  have hmap := map_threeTermRecSeq Complex.ofRealHom (1 : ℝ) w 3 2 n
  change ((threeTermRecSeq (1 : ℝ) w 3 2 n : ℝ) : ℂ) =
    threeTermRecSeq (1 : ℂ) (w : ℂ) 3 2 n at hmap
  rw [hmap, threeTermRecSeq_one_three_two_eq (w : ℂ) hn,
    show ((w : ℂ) ^ 3) = ((w ^ 3 : ℝ) : ℂ) by push_cast; rfl, eval_map_ofRealHom]
  push_cast; rfl

/-- At each sample point `φ_k = k * π / (n + 2)` (`(n + 2) / 3 < k` and `2 * k < n + 2`),
`φ_k ∈ (π/3, π/2)` and `(H32 n).eval (trig32 (2 * φ_k))` has strict sign `(-1) ^ (k + 1)`. -/
theorem H32_eval_trig32_sample_sign {n k : ℕ} (hn : n ≠ 1) (hk1 : (n + 2) / 3 < k)
    (hk2 : 2 * k < n + 2) :
    let φ := (k : ℝ) * Real.pi / ((n + 2 : ℕ) : ℝ)
    φ ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2) ∧
      0 < (-1 : ℝ) ^ (k + 1) * (H32 n).eval (trig32 (2 * φ)) := by
  have h3k : n + 2 < 3 * k := by omega
  have hden_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
  let φ : ℝ := (k : ℝ) * Real.pi / ((n + 2 : ℕ) : ℝ)
  have hφ_mem : φ ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2) := by
    refine ⟨?_, ?_⟩
    · rw [div_lt_div_iff₀ (by norm_num) hden_pos]
      have h3k' : ((n + 2 : ℕ) : ℝ) < 3 * (k : ℝ) := by exact_mod_cast h3k
      nlinarith [Real.pi_pos]
    · rw [div_lt_div_iff₀ hden_pos (by norm_num)]
      have h2k' : 2 * (k : ℝ) < ((n + 2 : ℕ) : ℝ) := by exact_mod_cast hk2
      nlinarith [Real.pi_pos]
  refine ⟨hφ_mem, ?_⟩
  obtain ⟨⟨hc0, hc12⟩, hsin_pos⟩ := cos_bounds_on_pi_div_three_to_two hφ_mem
  set c : ℝ := Real.cos φ; set R : ℝ := (2 * c) ^ (1 / 3 : ℝ)
  set w : ℝ := (1 - 4 * c ^ 2) / R ^ 2
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (by linarith) _
  have hR3 : R ^ 3 = 2 * c := rpow_one_div_three_pow_three (by linarith)
  have hw_pos : 0 < w := div_pos (by nlinarith) (sq_pos_of_pos hR_pos)
  have hw3 : w ^ 3 = trig32 (2 * φ) := by
    rw [trig32_eq_of_cos, div_pow, ← pow_mul, show 2 * 3 = 3 * 2 by rfl, pow_mul, hR3]
    congr 1 <;> ring
  have hclosed := threeTermRecSeq_one_trig32_closed hφ_mem n
  dsimp only at hclosed
  have h1 : (((n + 1 : ℕ) : ℝ) * φ) = (k : ℝ) * Real.pi - φ := by
    dsimp [φ]; push_cast; field_simp [hden_pos.ne']; ring
  have h2 : ((n : ℝ) * φ) = (k : ℝ) * Real.pi - 2 * φ := by
    dsimp [φ]; push_cast; field_simp [hden_pos.ne']; ring
  have hsin1 : Real.sin (((n + 1 : ℕ) : ℝ) * φ) = (-1 : ℝ) ^ (k + 1) * Real.sin φ := by
    rw [h1, Real.sin_nat_mul_pi_sub, pow_succ]; ring
  have hsin2 : Real.sin ((n : ℝ) * φ) = (-1 : ℝ) ^ (k + 1) * (2 * c * Real.sin φ) := by
    rw [h2, Real.sin_nat_mul_pi_sub, Real.sin_two_mul, pow_succ]; dsimp [c]; ring
  rw [hsin1, hsin2] at hclosed
  have hU_eq : R ^ n * threeTermRecSeq (1 : ℝ) w 3 2 n =
      ((-1 : ℝ) ^ (k + 1) + (-1 : ℝ) ^ n * (2 * c) ^ (n + 2)) / (8 * c ^ 2 + 1) := by
    rw [hclosed, show (-2 * c) ^ n = (-1 : ℝ) ^ n * (2 * c) ^ n by
      rw [show (-2 * c) = (-1 : ℝ) * (2 * c) by ring, mul_pow]]
    field_simp [hsin_pos.ne', (by positivity : 8 * c ^ 2 + 1 ≠ 0)]; ring
  have hsignU : 0 < (-1 : ℝ) ^ (k + 1) * (R ^ n * threeTermRecSeq (1 : ℝ) w 3 2 n) := by
    rw [hU_eq, mul_div_assoc']; refine div_pos ?_ (by positivity)
    have hmul1 : (-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ (k + 1) = 1 := by
      rw [← mul_pow, show (-1 : ℝ) * (-1 : ℝ) = 1 by norm_num, one_pow]
    have hpow_lt : (2 * c) ^ (n + 2) < 1 := pow_lt_one₀ (by linarith) (by linarith) (by omega)
    have hpow_nn : 0 ≤ (2 * c) ^ (n + 2) := pow_nonneg (by linarith) _
    have hs_bound : -1 ≤ (-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ n := by
      rcases neg_one_pow_eq_or ℝ (k + 1) with h | h <;>
        rcases neg_one_pow_eq_or ℝ n with h' | h' <;> rw [h, h'] <;> norm_num
    nlinarith
  rw [threeTermRecSeq_one_three_two_real_eq w hn, hw3] at hsignU
  have heq_mul : (-1 : ℝ) ^ (k + 1) * (R ^ n * (w ^ ((2 * n) % 3) *
      (H32 n).eval (trig32 (2 * φ)))) =
      (R ^ n * w ^ ((2 * n) % 3)) * ((-1 : ℝ) ^ (k + 1) * (H32 n).eval (trig32 (2 * φ))) := by
    ring
  rw [heq_mul] at hsignU
  exact pos_of_mul_pos_right hsignU (mul_pos (pow_pos hR_pos n) (pow_pos hw_pos _)).le

private lemma exists_large_eval_sign_H32 {n : ℕ} (hn : n ≠ 1) (hdeg : 0 < (H32 n).natDegree)
    (B : ℝ) : ∃ M : ℝ, B < M ∧ 0 < (-1 : ℝ) ^ (n / 2) * (H32 n).eval M := by
  let P : ℝ[X] := C ((-1 : ℝ) ^ (n / 2)) * H32 n
  have hlc_H : (H32 n).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (H32_ne_zero hn)
  have hdeg_P : P.natDegree = (H32 n).natDegree := by
    dsimp [P]; rw [natDegree_C_mul (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))]
  have hdeg_pos : 0 < P.degree := natDegree_pos_iff_degree_pos.mp (hdeg_P ▸ hdeg)
  have hlc_P : 0 < P.leadingCoeff := by
    dsimp [P]
    rw [leadingCoeff_mul, leadingCoeff_C, H32_leadingCoeff hn]
    have hmul : (-1 : ℝ) ^ (n / 2) * (-1 : ℝ) ^ (n / 2) = 1 := by
      rw [← mul_pow, show (-1 : ℝ) * (-1 : ℝ) = 1 by norm_num, one_pow]
    have hch : (0 : ℝ) < Nat.choose (n / 2) (3 * (n / 2) - n) := by
      have hne : (Nat.choose (n / 2) (3 * (n / 2) - n) : ℝ) ≠ 0 := fun h0 ↦ by
        have hlc0 := H32_leadingCoeff hn; rw [h0, mul_zero] at hlc0; exact hlc_H hlc0
      exact lt_of_le_of_ne (Nat.cast_nonneg _) hne.symm
    nlinarith
  obtain ⟨B₀, hB₀⟩ := Filter.eventually_atTop.mp
    (Filter.tendsto_atTop.mp (P.tendsto_atTop_of_leadingCoeff_nonneg hdeg_pos hlc_P.le) 1)
  refine ⟨max B₀ (B + 1), lt_of_lt_of_le (by linarith) (le_max_right _ _), ?_⟩
  have hge := hB₀ (max B₀ (B + 1)) (le_max_left _ _)
  have hP_eval : P.eval (max B₀ (B + 1)) =
      (-1 : ℝ) ^ (n / 2) * (H32 n).eval (max B₀ (B + 1)) := by simp [P]
  linarith

private lemma H32_exists_sign_mesh {n : ℕ} (hn : n ≠ 1) (hDpos : 0 < n / 2 - (n + 2) / 3) :
    ∃ x : Fin (n / 2 - (n + 2) / 3 + 1) → ℝ,
      0 < x 0 ∧ StrictMono x ∧
        ∀ j : Fin (n / 2 - (n + 2) / 3 + 1),
          0 < (-1 : ℝ) ^ ((n + 2) / 3 + 1 + j.val + 1) * (H32 n).eval (x j) := by
  set D : ℕ := n / 2 - (n + 2) / 3
  have hn6 : 6 ≤ n := by omega
  let a : ℕ := (n + 2) / 3 + 1
  let φfun : ℕ → ℝ := fun k ↦ (k : ℝ) * Real.pi / ((n + 2 : ℕ) : ℝ)
  let uval : ℕ → ℝ := fun k ↦ trig32 (2 * φfun k)
  have hu_pos : ∀ k : ℕ, (n + 2) / 3 < k → 2 * k < n + 2 → 0 < uval k := by
    intro k hk1 hk2
    have hs := H32_eval_trig32_sample_sign hn hk1 hk2
    have hmono := trig32_two_mul_strictMonoOn ⟨le_rfl, by linarith [Real.pi_pos]⟩
      ⟨hs.1.1.le, hs.1.2⟩ hs.1.1
    simpa [uval, φfun, trig32_two_mul_pi_div_three,
      show 2 * (Real.pi / 3) = 2 * Real.pi / 3 by ring] using hmono
  have hu_lt : ∀ k₁ k₂ : ℕ, (n + 2) / 3 < k₁ → k₁ < k₂ → 2 * k₂ < n + 2 →
      uval k₁ < uval k₂ := by
    intro k₁ k₂ hk1 h12 hk2
    have hs1 := H32_eval_trig32_sample_sign hn hk1 (by omega)
    have hs2 := H32_eval_trig32_sample_sign hn (by omega) hk2
    have hφ_lt : φfun k₁ < φfun k₂ := by
      dsimp [φfun]
      exact div_lt_div_of_pos_right
        (mul_lt_mul_of_pos_right (by exact_mod_cast h12) Real.pi_pos) (by positivity)
    exact trig32_two_mul_strictMonoOn ⟨hs1.1.1.le, hs1.1.2⟩ ⟨hs2.1.1.le, hs2.1.2⟩ hφ_lt
  by_cases hodd : Odd n
  · have hn_mod : n % 2 = 1 := Nat.odd_iff.mp hodd
    refine ⟨fun j ↦ uval (a + j.val),
      hu_pos a (by dsimp [a]; omega) (by dsimp [a]; omega),
      fun i j hij ↦ hu_lt (a + i.val) (a + j.val) (by dsimp [a]; omega)
        (Nat.add_lt_add_left hij a) (by dsimp [a, D] at *; omega),
      fun j ↦ (H32_eval_trig32_sample_sign hn (k := a + j.val) (by dsimp [a]; omega)
        (by dsimp [a, D] at *; omega)).2⟩
  · have heven : n % 2 = 0 := Nat.even_iff.mp (Nat.not_odd_iff_even.mp hodd)
    obtain ⟨M, hM_gt, hM_sign⟩ :=
      exists_large_eval_sign_H32 hn (by rw [H32_natDegree hn]; exact hDpos) (uval (a + (D - 1)))
    let x : Fin (D + 1) → ℝ := fun j ↦ if j.val < D then uval (a + j.val) else M
    have hx_lt : ∀ j : Fin (D + 1), j.val < D → x j = uval (a + j.val) := fun j hj ↦ ite_eq_left hj
    have hx_eq : ∀ j : Fin (D + 1), ¬ j.val < D → x j = M := fun j hj ↦ ite_eq_right hj
    refine ⟨x, ?_, ?_, ?_⟩
    · rw [hx_lt 0 (by simpa using hDpos)]
      exact hu_pos a (by dsimp [a]; omega) (by dsimp [a, D] at *; omega)
    · intro i j hij
      rcases (by omega : j.val < D ∨ j.val = D) with hj_lt | hj_eq
      · rw [hx_lt i (Nat.lt_trans hij hj_lt), hx_lt j hj_lt]
        exact hu_lt (a + i.val) (a + j.val) (by dsimp [a]; omega)
          (Nat.add_lt_add_left hij a) (by dsimp [a, D] at *; omega)
      · rw [hx_lt i (by omega), hx_eq j (by omega)]
        rcases eq_or_lt_of_le (by omega : i.val ≤ D - 1) with hi_eq | _
        · rw [hi_eq]; exact hM_gt
        · exact (hu_lt (a + i.val) (a + (D - 1)) (by dsimp [a]; omega)
            (by omega) (by dsimp [a, D] at *; omega)).trans hM_gt
    · intro j
      by_cases hj : j.val < D
      · rw [hx_lt j hj]
        exact (H32_eval_trig32_sample_sign hn (k := a + j.val) (by dsimp [a]; omega)
          (by dsimp [a, D] at *; omega)).2
      · rw [hx_eq j hj, show a + j.val + 1 = n / 2 + 2 by dsimp [a, D] at *; omega,
          pow_add, show (-1 : ℝ) ^ 2 = 1 by norm_num, mul_one]
        exact hM_sign

/-- Every complex root of `(H32 n).map Complex.ofRealHom` (`n ≠ 1`) is a positive real number. -/
theorem H32_root_mem_Ioi {n : ℕ} (hn : n ≠ 1) {u : ℂ}
    (hu : ((H32 n).map Complex.ofRealHom).IsRoot u) :
    ∃ r ∈ Set.Ioi (0 : ℝ), u = (r : ℂ) := by
  classical
  set D : ℕ := n / 2 - (n + 2) / 3
  have hD_eq : (H32 n).natDegree = D := H32_natDegree hn
  let P : ℂ[X] := (H32 n).map Complex.ofRealHom
  have hP_ne : P ≠ 0 := Polynomial.map_ne_zero (H32_ne_zero hn)
  have hP_deg : P.natDegree = D := by
    dsimp [P]
    rw [Polynomial.natDegree_map_eq_of_injective
      (show Function.Injective Complex.ofRealHom from Complex.ofReal_injective), hD_eq]
  rcases Nat.eq_zero_or_pos D with hD0 | hDpos
  · exfalso
    have hP_eq : P = C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (hP_deg.trans hD0)
    have hc0 : P.coeff 0 ≠ 0 := fun h0 ↦ hP_ne (by rw [hP_eq, h0, map_zero])
    have hu' : P.eval u = 0 := hu
    rw [hP_eq, eval_C] at hu'; exact hc0 hu'
  · obtain ⟨x, hx0, hx_mono, hx_sign⟩ := H32_exists_sign_mesh hn hDpos
    have hr_exists : ∀ i : Fin D,
        ∃ r ∈ Set.Ioo (x i.castSucc) (x i.succ), (H32 n).eval r = 0 := fun i ↦ by
      let s : ℝ := (-1 : ℝ) ^ ((n + 2) / 3 + 1 + i.val + 1)
      have hs0 : 0 < s * (H32 n).eval (x i.castSucc) := hx_sign i.castSucc
      have hs1_raw := hx_sign i.succ
      have hs1_eq : (-1 : ℝ) ^ ((n + 2) / 3 + 1 + i.succ.val + 1) = -s := by
        rw [Fin.val_succ, show (n + 2) / 3 + 1 + (i.val + 1) + 1 =
          ((n + 2) / 3 + 1 + i.val + 1) + 1 by omega, pow_succ]
        dsimp [s]; ring
      rw [hs1_eq] at hs1_raw
      let f : ℝ → ℝ := fun t ↦ s * (H32 n).eval t
      have hf_cont : ContinuousOn f (Set.Icc (x i.castSucc) (x i.succ)) :=
        (continuous_const.mul (H32 n).continuous).continuousOn
      obtain ⟨r, hr_mem, hr_eq⟩ :=
        intermediate_value_Ioo' (hx_mono i.castSucc_lt_succ).le hf_cont ⟨by linarith, hs0⟩
      have hmul0 : s * (H32 n).eval r = 0 := hr_eq
      exact ⟨r, hr_mem, (mul_eq_zero.mp hmul0).resolve_left
        (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))⟩
    choose r hr_mem hr_eval using hr_exists
    have hr_pos : ∀ i : Fin D, 0 < r i := fun i ↦
      hx0.trans_le (hx_mono.monotone (Fin.zero_le _)) |>.trans (hr_mem i).1
    have hr_mono : StrictMono r := fun i j hij ↦
      (hr_mem i).2.trans_le (hx_mono.monotone (hij : i.succ ≤ j.castSucc)) |>.trans (hr_mem j).1
    let S : Finset ℂ := Finset.univ.image (fun i : Fin D ↦ (r i : ℂ))
    have hS_card : S.card = D := by
      dsimp [S]
      rw [Finset.card_image_of_injective Finset.univ
        (fun i j h ↦ hr_mono.injective (Complex.ofReal_injective h)), Finset.card_fin]
    have hS_sub : S ⊆ P.roots.toFinset := by
      intro w hw
      rw [Finset.mem_image] at hw
      obtain ⟨i, -, rfl⟩ := hw
      rw [Multiset.mem_toFinset, mem_roots hP_ne, IsRoot.def]
      dsimp [P]
      rw [eval_map_ofRealHom, hr_eval i, Complex.ofReal_zero]
    have hcard_le : P.roots.toFinset.card ≤ S.card := by
      rw [hS_card, ← hP_deg]
      exact (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P)
    have hu_mem : u ∈ S := by
      rw [Finset.eq_of_subset_of_card_le hS_sub hcard_le, Multiset.mem_toFinset, mem_roots hP_ne]
      exact hu
    rw [Finset.mem_image] at hu_mem
    obtain ⟨i, -, rfl⟩ := hu_mem
    exact ⟨r i, hr_pos i, rfl⟩

/-- Every real root of `H32 n` (`n ≠ 1`) is positive. -/
theorem H32_real_root_pos {n : ℕ} (hn : n ≠ 1) {r : ℝ} (hr : (H32 n).IsRoot r) : 0 < r := by
  have hc : ((H32 n).map Complex.ofRealHom).IsRoot (r : ℂ) := by
    rw [IsRoot.def, eval_map_ofRealHom, hr.eq_zero, Complex.ofReal_zero]
  obtain ⟨r', hr', heq⟩ := H32_root_mem_Ioi hn hc
  rw [Complex.ofReal_injective heq]; exact hr'

/-- Every complex root of `(H32 n).map Complex.ofRealHom` (`n ≠ 1`) has the form
`(trig32 (2 * φ) : ℂ)` for some `φ ∈ (π/3, π/2)`. -/
theorem H32_complex_root_eq_ofReal_trig32 {n : ℕ} (hn : n ≠ 1) {u : ℂ}
    (hu : ((H32 n).map Complex.ofRealHom).IsRoot u) :
    ∃ φ ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2), u = (trig32 (2 * φ) : ℂ) := by
  obtain ⟨r, hr_pos, rfl⟩ := H32_root_mem_Ioi hn hu
  have hr_mem : r ∈ (fun φ ↦ trig32 (2 * φ)) '' Set.Ioo (Real.pi / 3) (Real.pi / 2) := by
    rw [trig32_two_mul_image_Ioo]; exact hr_pos
  obtain ⟨φ, hφ, rfl⟩ := hr_mem
  exact ⟨φ, hφ, rfl⟩

/-- **`(k, l) = (3, 2)` Main Theorem (`n ≠ 1` form)**: every zero `z` of `P_n` (`n ≠ 1`) with
`A(z) ≠ 0` and `B(z) ≠ 0` satisfies `(B(z)^3 / A(z)^2).im = 0` and `0 ≤ (B(z)^3 / A(z)^2).re`. -/
theorem thm_32_of_ne_one {A B : ℂ[X]} {n : ℕ} {z : ℂ} (hn : n ≠ 1)
    (hz : (threeTermRecSeq A B 3 2 n).IsRoot z) (hAz : A.eval z ≠ 0) (hBz : B.eval z ≠ 0) :
    (B.eval z ^ 3 / A.eval z ^ 2).im = 0 ∧ 0 ≤ (B.eval z ^ 3 / A.eval z ^ 2).re := by
  obtain ⟨ζ, hζ3⟩ := IsAlgClosed.exists_pow_nat_eq (A.eval z) (by norm_num : 0 < 3)
  have hζ0 : ζ ≠ 0 := fun h0 ↦ hAz (by rw [h0, zero_pow (by norm_num)] at hζ3; exact hζ3.symm)
  let w : ℂ := B.eval z / ζ ^ 2
  have hw0 : w ≠ 0 := div_ne_zero hBz (pow_ne_zero 2 hζ0)
  have hsc := threeTermRecSeq_const_scale (B := B.eval z) hζ0 hζ3 2 n
  rw [show threeTermRecSeq (A.eval z) (B.eval z) 3 2 n = 0 by simpa [IsRoot.def] using hz] at hsc
  have hP1 : threeTermRecSeq (1 : ℂ) w 3 2 n = 0 :=
    (mul_eq_zero.mp hsc.symm).resolve_left (pow_ne_zero n hζ0)
  rw [threeTermRecSeq_one_three_two_eq w hn] at hP1
  have hroot : ((H32 n).map Complex.ofRealHom).IsRoot (w ^ 3) :=
    (mul_eq_zero.mp hP1).resolve_left (pow_ne_zero ((2 * n) % 3) hw0)
  obtain ⟨r, hr_pos, hr_eq⟩ := H32_root_mem_Ioi hn hroot
  have hratio : B.eval z ^ 3 / A.eval z ^ 2 = (r : ℂ) := by
    calc B.eval z ^ 3 / A.eval z ^ 2 = (B.eval z / ζ ^ 2) ^ 3 := by
          rw [div_pow, ← pow_mul, show 2 * 3 = 3 * 2 by rfl, pow_mul, hζ3]
      _ = (r : ℂ) := hr_eq
  rw [hratio, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, hr_pos.le⟩

/-- **`(k, l) = (3, 2)` Main Theorem (`P_n ≠ 0` form)**: every zero `z` of a nonzero polynomial
`threeTermRecSeq A B 3 2 n` satisfying `A(z) ≠ 0` and `B(z) ≠ 0` lies on `(B^3 / A^2).im = 0` with
`0 ≤ (B^3 / A^2).re`. -/
theorem thm_32 {A B : ℂ[X]} {n : ℕ} {z : ℂ} (hP : threeTermRecSeq A B 3 2 n ≠ 0)
    (hz : (threeTermRecSeq A B 3 2 n).IsRoot z) (hAz : A.eval z ≠ 0) (hBz : B.eval z ≠ 0) :
    (B.eval z ^ 3 / A.eval z ^ 2).im = 0 ∧ 0 ≤ (B.eval z ^ 3 / A.eval z ^ 2).re := by
  have hn : n ≠ 1 := fun h ↦
    hP (by subst h; exact threeTermRecSeq_one_of_two_le_two_le A B (by decide) (by decide))
  exact thm_32_of_ne_one hn hz hAz hBz

/-- Ndikubwayo's sign conjecture holds unconditionally at `(k, l) = (3, 2)`. -/
theorem ndikubwayoSignConjectureAt_three_two : NdikubwayoSignConjectureAt 3 2 := by
  rw [ndikubwayoSignConjectureAt_iff_cases]
  intro A B n z hP hz hAz hBz
  obtain ⟨him, hre⟩ := thm_32 hP hz hAz hBz
  refine ⟨him, fun h3 ↦ absurd h3 (by decide), fun _ h2 ↦ absurd h2 (by decide), fun _ _ ↦ hre⟩

/-- Shapiro's three-term conjecture holds unconditionally at `(k, l) = (3, 2)`. -/
theorem shapiroThreeTermConjectureAt_three_two : ShapiroThreeTermConjectureAt 3 2 :=
  ndikubwayoSignConjectureAt_three_two.shapiroThreeTermConjectureAt

end RootCountingAndMain

/-! ### Part 3: Repaired Quotient Lemma and Density on `Gamma32` -/

section Kab1AndDensity

private lemma threeTermRecSeq_kab1_identity {ξ₂ ξ₃ : ℂ} (hsum : ξ₂ + ξ₃ + 1 = 0) (m : ℕ) :
    (1 - ξ₂) * (1 - ξ₃) * (ξ₂ - ξ₃) * threeTermRecSeq (-ξ₂ * ξ₃) (ξ₂ * ξ₃ - 1) 3 2 m =
      (ξ₂ - ξ₃) + ξ₂ ^ (m + 2) * (ξ₃ - 1) - ξ₃ ^ (m + 2) * (ξ₂ - 1) := by
  let A₀ : ℂ := -ξ₂ * ξ₃
  let B₀ : ℂ := ξ₂ * ξ₃ - 1
  let D₀ : ℂ := (1 - ξ₂) * (1 - ξ₃) * (ξ₂ - ξ₃)
  let G : ℕ → ℂ := fun k ↦ (ξ₂ - ξ₃) + ξ₂ ^ (k + 2) * (ξ₃ - 1) - ξ₃ ^ (k + 2) * (ξ₂ - 1)
  change D₀ * threeTermRecSeq A₀ B₀ 3 2 m = G m
  have hG_rec : ∀ k : ℕ, G (k + 3) + B₀ * G (k + 1) + A₀ * G k = 0 := by
    intro k
    have hr1 : (1 : ℂ) ^ 3 + B₀ * 1 + A₀ = 0 := by dsimp [A₀, B₀]; ring
    have hr2 : ξ₂ ^ 3 + B₀ * ξ₂ + A₀ = 0 := by
      dsimp [A₀, B₀]; linear_combination (ξ₂ ^ 2 - ξ₂) * hsum
    have hr3 : ξ₃ ^ 3 + B₀ * ξ₃ + A₀ = 0 := by
      dsimp [A₀, B₀]; linear_combination (ξ₃ ^ 2 - ξ₃) * hsum
    dsimp [G]
    rw [show k + 3 + 2 = (k + 2) + 3 by omega, show k + 1 + 2 = (k + 2) + 1 by omega,
      pow_add ξ₂ (k + 2) 3, pow_succ ξ₂ (k + 2), pow_add ξ₃ (k + 2) 3, pow_succ ξ₃ (k + 2)]
    linear_combination (ξ₂ - ξ₃) * hr1 + (ξ₂ ^ (k + 2) * (ξ₃ - 1)) * hr2 -
      (ξ₃ ^ (k + 2) * (ξ₂ - 1)) * hr3
  induction m using Nat.strong_induction_on with
  | ind m ih =>
      rcases m with _ | _ | _ | k
      · dsimp [D₀, G]; rw [threeTermRecSeq_zero, mul_one]; ring
      · rw [threeTermRecSeq_one_of_two_le_two_le A₀ B₀ (by decide) (by decide), mul_zero]
        have hξ₃ : ξ₃ = -1 - ξ₂ := by linear_combination hsum
        dsimp [G]; rw [hξ₃]; ring
      · have hP2 : threeTermRecSeq A₀ B₀ 3 2 2 = -B₀ := by
          rw [threeTermRecSeq_of_le_of_lt (by decide : 1 ≤ 2) (le_refl 2) (by decide : 2 < 3),
            Nat.sub_self, threeTermRecSeq_zero, mul_one]
        have hξ₃ : ξ₃ = -1 - ξ₂ := by linear_combination hsum
        rw [hP2]; dsimp [D₀, B₀, G]; rw [hξ₃]; ring
      · have ih1 := ih (k + 1) (by omega)
        have ih0 := ih k (by omega)
        have hrec := threeTermRecSeq_add_recurrence A₀ B₀ (by decide : 1 ≤ 2) (by decide : 2 ≤ 3) k
        rw [show k + 3 - 2 = k + 1 by omega] at hrec
        linear_combination D₀ * hrec - hG_rec k - B₀ * ih1 - A₀ * ih0

private lemma threeTermRecSeq_kab1_eq_zero_iff {ξ₂ ξ₃ : ℂ} {n : ℕ} (hn : 1 ≤ n)
    (hξ₂1 : ξ₂ ≠ 1) (hξ₃1 : ξ₃ ≠ 1) (hne : ξ₂ ≠ ξ₃) (hsum : ξ₂ + ξ₃ + 1 = 0) :
    threeTermRecSeq (-ξ₂ * ξ₃) (ξ₂ * ξ₃ - 1) 3 2 (n - 1) = 0 ↔
      (ξ₂ ^ (n + 1) - 1) / (ξ₂ - 1) = (ξ₃ ^ (n + 1) - 1) / (ξ₃ - 1) := by
  have hid := threeTermRecSeq_kab1_identity hsum (n - 1)
  rw [show n - 1 + 2 = n + 1 by omega] at hid
  have h21 : ξ₂ - 1 ≠ 0 := sub_ne_zero.mpr hξ₂1
  have h31 : ξ₃ - 1 ≠ 0 := sub_ne_zero.mpr hξ₃1
  have hD : (1 - ξ₂) * (1 - ξ₃) * (ξ₂ - ξ₃) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hξ₂1.symm) (sub_ne_zero.mpr hξ₃1.symm))
      (sub_ne_zero.mpr hne)
  constructor
  · intro h0
    rw [h0, mul_zero] at hid
    rw [div_eq_div_iff h21 h31]
    linear_combination hid.symm
  · intro heq
    rw [div_eq_div_iff h21 h31] at heq
    have hG0 : (ξ₂ - ξ₃) + ξ₂ ^ (n + 1) * (ξ₃ - 1) - ξ₃ ^ (n + 1) * (ξ₂ - 1) = 0 := by
      linear_combination heq
    rw [hG0] at hid
    exact (mul_eq_zero.mp hid).resolve_left hD

private lemma exp_I_neg_mul_eq (φ : ℝ) :
    Complex.exp (-Complex.I * φ) = (Real.cos φ : ℂ) - (Real.sin φ : ℂ) * Complex.I := by
  rw [show -Complex.I * (φ : ℂ) = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
  push_cast; ring

private lemma cubic_factorization_trig32 {φ : ℝ}
    (hφ : φ ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2)) :
    let c := Real.cos φ
    let R := (2 * c) ^ (1 / 3 : ℝ)
    let w : ℝ := (1 - 4 * c ^ 2) / R ^ 2
    let r₁ : ℂ := (R : ℂ) * Complex.exp (-Complex.I * φ)
    let r₂ : ℂ := (R : ℂ) * Complex.exp (Complex.I * φ)
    let r₃ : ℂ := -((R : ℂ)⁻¹ ^ 2)
    (X - C r₁) * (X - C r₂) * (X - C r₃) = X ^ 3 + C (w : ℂ) * X ^ 2 + 1 ∧
      (r₁ ≠ 0 ∧ r₂ ≠ 0 ∧ r₃ ≠ 0) ∧ (r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₂ ≠ r₃) ∧
      (r₁ / r₂ ∈ C1 ∧ r₂ / r₁ ∈ C1 ∧ r₁ / r₃ ∈ C2 ∧ r₂ / r₃ ∈ C2 ∧
        r₃ / r₁ ∈ C3 ∧ r₃ / r₂ ∈ C3) := by
  obtain ⟨⟨hc0, hc12⟩, _⟩ := cos_bounds_on_pi_div_three_to_two hφ
  set c : ℝ := Real.cos φ
  set R : ℝ := (2 * c) ^ (1 / 3 : ℝ)
  set w : ℝ := (1 - 4 * c ^ 2) / R ^ 2
  set r₁ : ℂ := (R : ℂ) * Complex.exp (-Complex.I * φ)
  set r₂ : ℂ := (R : ℂ) * Complex.exp (Complex.I * φ)
  set r₃ : ℂ := -((R : ℂ)⁻¹ ^ 2)
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (by linarith) _
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
  have hR3 : R ^ 3 = 2 * c := rpow_one_div_three_pow_three (by linarith)
  have hR3_c : (R : ℂ) ^ 3 = 2 * (c : ℂ) := by exact_mod_cast hR3
  have hexp_sum : Complex.exp (-Complex.I * φ) + Complex.exp (Complex.I * φ) = 2 * (c : ℂ) := by
    rw [exp_I_neg_mul_eq, mul_comm Complex.I _, Complex.exp_ofReal_mul_I]; dsimp [c]; ring
  have hexp_prod : Complex.exp (-Complex.I * φ) * Complex.exp (Complex.I * φ) = 1 := by
    rw [← Complex.exp_add, show -Complex.I * φ + Complex.I * φ = 0 by ring, Complex.exp_zero]
  have hprod12 : r₁ * r₂ = (R : ℂ) ^ 2 := by
    dsimp [r₁, r₂]
    calc (R : ℂ) * Complex.exp (-Complex.I * φ) * ((R : ℂ) * Complex.exp (Complex.I * φ))
        = (R : ℂ) ^ 2 * (Complex.exp (-Complex.I * φ) * Complex.exp (Complex.I * φ)) := by ring
      _ = (R : ℂ) ^ 2 := by rw [hexp_prod, mul_one]
  have hsum12 : r₁ + r₂ = 2 * (c : ℂ) * (R : ℂ) := by
    dsimp [r₁, r₂]
    calc (R : ℂ) * Complex.exp (-Complex.I * φ) + (R : ℂ) * Complex.exp (Complex.I * φ)
        = (R : ℂ) * (Complex.exp (-Complex.I * φ) + Complex.exp (Complex.I * φ)) := by ring
      _ = 2 * (c : ℂ) * (R : ℂ) := by rw [hexp_sum]; ring
  have hcub : (X - C r₁) * (X - C r₂) * (X - C r₃) = X ^ 3 + C (w : ℂ) * X ^ 2 + 1 := by
    have hcoeff0 : -(r₁ * r₂ * r₃) = 1 := by rw [hprod12]; dsimp [r₃]; field_simp [hR_ne]
    have hcoeff1 : r₁ * r₂ + r₁ * r₃ + r₂ * r₃ = 0 := by
      calc r₁ * r₂ + r₁ * r₃ + r₂ * r₃ = r₁ * r₂ + (r₁ + r₂) * r₃ := by ring
        _ = (R : ℂ) ^ 2 + (2 * (c : ℂ) * (R : ℂ)) * (-((R : ℂ)⁻¹ ^ 2)) := by rw [hprod12, hsum12]
        _ = (R : ℂ) ^ 2 - (R : ℂ) ^ 3 * (R : ℂ) * ((R : ℂ)⁻¹ ^ 2) := by rw [← hR3_c]; ring
        _ = 0 := by field_simp [hR_ne]; ring
    have hcoeff2 : -(r₁ + r₂ + r₃) = (w : ℂ) := by
      rw [hsum12]; dsimp [r₃, w]; push_cast
      have hpow4 : 4 * (c : ℂ) ^ 2 = (R : ℂ) ^ 6 := by
        rw [show (R : ℂ) ^ 6 = ((R : ℂ) ^ 3) ^ 2 by ring, hR3_c]; ring
      rw [← hR3_c, hpow4]; field_simp [hR_ne]; ring
    calc (X - C r₁) * (X - C r₂) * (X - C r₃)
        = X ^ 3 + C (-(r₁ + r₂ + r₃)) * X ^ 2 + C (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) * X +
            C (-(r₁ * r₂ * r₃)) := by simp only [map_neg, map_add, map_mul]; ring
      _ = X ^ 3 + C (w : ℂ) * X ^ 2 + 1 := by
          rw [hcoeff0, hcoeff1, hcoeff2, map_zero, zero_mul, add_zero, map_one]
  have hr1_ne : r₁ ≠ 0 := mul_ne_zero hR_ne (Complex.exp_ne_zero _)
  have hr2_ne : r₂ ≠ 0 := mul_ne_zero hR_ne (Complex.exp_ne_zero _)
  have hr3_ne : r₃ ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 (inv_ne_zero hR_ne))
  have hr1_norm : ‖r₁‖ = R := by
    dsimp [r₁]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le,
      show -Complex.I * (φ : ℂ) = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hr2_norm : ‖r₂‖ = R := by
    dsimp [r₂]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le,
      mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hr3_norm : ‖r₃‖ = R⁻¹ ^ 2 := by
    dsimp [r₃]; rw [norm_neg, norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
  have hR_lt_r3 : R < R⁻¹ ^ 2 := by
    have hR3_lt : R ^ 3 < 1 := by linarith
    have : R * R ^ 2 < 1 := by rwa [← pow_succ' R 2]
    rw [inv_pow, ← one_div, lt_div_iff₀ (sq_pos_of_pos hR_pos)]; exact this
  have hr13_ne : r₁ ≠ r₃ := fun h ↦ by linarith [h ▸ hr1_norm, hr3_norm]
  have hr23_ne : r₂ ≠ r₃ := fun h ↦ by linarith [h ▸ hr2_norm, hr3_norm]
  have hr21_eq : r₂ / r₁ = Complex.exp ((2 * φ : ℝ) * Complex.I) := by
    dsimp [r₁, r₂]; rw [mul_div_mul_left _ _ hR_ne, ← Complex.exp_sub]; congr 1; push_cast; ring
  have hr12_eq : r₁ / r₂ = Complex.exp ((-2 * φ : ℝ) * Complex.I) := by
    dsimp [r₁, r₂]; rw [mul_div_mul_left _ _ hR_ne, ← Complex.exp_sub]; congr 1; push_cast; ring
  have hcos2 : Real.cos (2 * φ) < -1 / 2 := by rw [Real.cos_two_mul]; nlinarith
  have hr21_C1 : r₂ / r₁ ∈ C1 := by
    rw [mem_C1_iff, hr21_eq, Complex.norm_exp_ofReal_mul_I, Complex.exp_ofReal_mul_I_re]
    exact ⟨rfl, hcos2.le⟩
  have hr12_C1 : r₁ / r₂ ∈ C1 := by
    rw [mem_C1_iff, hr12_eq, Complex.norm_exp_ofReal_mul_I, Complex.exp_ofReal_mul_I_re,
      show -2 * φ = -(2 * φ) by ring, Real.cos_neg]
    exact ⟨rfl, hcos2.le⟩
  have hr12_ne : r₁ ≠ r₂ := fun h ↦ by
    have hre := congrArg Complex.re ((div_eq_one_iff_eq hr2_ne).mpr h)
    have hC1 := (mem_C1_iff.mp hr12_C1).2
    rw [hre, Complex.one_re] at hC1; linarith
  have hC2_aux : ∀ s : ℝ, s ^ 2 = 1 →
      -((2 * c : ℝ) : ℂ) * Complex.exp ((s * φ : ℝ) * Complex.I) ∈ C2 := by
    intro s hs
    have hcs : Real.cos (2 * s * φ) = 2 * c ^ 2 - 1 := by
      rw [show 2 * s * φ = s * (2 * φ) by ring]
      rcases sq_eq_one_iff.mp hs with rfl | rfl <;> simp [Real.cos_two_mul, c]
    have hsn : Real.sin (2 * s * φ) = 2 * Real.sin (s * φ) * Real.cos (s * φ) := by
      rw [show 2 * s * φ = 2 * (s * φ) by ring, Real.sin_two_mul]
    have hcs1 : Real.cos (s * φ) = c := by
      rcases sq_eq_one_iff.mp hs with rfl | rfl <;> simp [c]
    have hadd : -((2 * c : ℝ) : ℂ) * Complex.exp ((s * φ : ℝ) * Complex.I) + 1 =
        -Complex.exp ((2 * s * φ : ℝ) * Complex.I) := by
      rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
      apply Complex.ext
      · simp only [Complex.add_re, Complex.neg_re, Complex.neg_im, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re,
          mul_zero, sub_zero, mul_one, add_zero]
        rw [hcs, hcs1]; ring
      · simp only [Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_im,
          mul_zero, mul_one, add_zero]
        rw [hsn, hcs1]; ring
    rw [mem_C2_iff, hadd, norm_neg, Complex.norm_exp_ofReal_mul_I]
    refine ⟨rfl, ?_⟩
    simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    rw [hcs1]; nlinarith
  have hr23_C2 : r₂ / r₃ ∈ C2 := by
    have heq : r₂ / r₃ = -((2 * c : ℝ) : ℂ) * Complex.exp ((1 * φ : ℝ) * Complex.I) := by
      dsimp [r₂, r₃]; rw [Complex.ofReal_mul, Complex.ofReal_ofNat, ← hR3_c, one_mul,
        mul_comm Complex.I _]; field_simp [hR_ne]
    rw [heq]; exact hC2_aux 1 (one_pow 2)
  have hr13_C2 : r₁ / r₃ ∈ C2 := by
    have heq : r₁ / r₃ = -((2 * c : ℝ) : ℂ) * Complex.exp (((-1 : ℝ) * φ : ℝ) * Complex.I) := by
      dsimp [r₁, r₃]; rw [Complex.ofReal_mul, Complex.ofReal_ofNat, ← hR3_c]; push_cast
      field_simp [hR_ne]
    rw [heq]; exact hC2_aux (-1) (neg_one_sq)
  have hr31_C3 : r₃ / r₁ ∈ C3 := by
    rw [show r₃ / r₁ = (r₁ / r₃)⁻¹ by rw [inv_div]]
    exact inv_mem_C3_of_mem_C2 hr13_C2 (div_ne_zero hr1_ne hr3_ne)
  have hr32_C3 : r₃ / r₂ ∈ C3 := by
    rw [show r₃ / r₂ = (r₂ / r₃)⁻¹ by rw [inv_div]]
    exact inv_mem_C3_of_mem_C2 hr23_C2 (div_ne_zero hr2_ne hr3_ne)
  exact ⟨hcub, ⟨hr1_ne, hr2_ne, hr3_ne⟩, ⟨hr12_ne, hr13_ne, hr23_ne⟩,
    ⟨hr12_C1, hr21_C1, hr13_C2, hr23_C2, hr31_C3, hr32_C3⟩⟩

/-- Repaired root-quotient lemma for `(3, 2)`: for `n ≥ 3` and `ξ₂, ξ₃ ∈ ℂ \ {0, 1}` with
`ξ₂ ≠ ξ₃`, `ξ₂ + ξ₃ + 1 = 0`, and `(ξ₂ ^ (n + 1) - 1) / (ξ₂ - 1) = (ξ₃ ^ (n + 1) - 1) / (ξ₃ - 1)`,
both `ξ₂` and `ξ₃` lie on `Gamma32`. -/
theorem lemma_kab1_repaired {ξ₂ ξ₃ : ℂ} {n : ℕ} (hn : 3 ≤ n) (hξ₂0 : ξ₂ ≠ 0) (hξ₃0 : ξ₃ ≠ 0)
    (hξ₂1 : ξ₂ ≠ 1) (hξ₃1 : ξ₃ ≠ 1) (hne : ξ₂ ≠ ξ₃) (hsum : ξ₂ + ξ₃ + 1 = 0)
    (heq : (ξ₂ ^ (n + 1) - 1) / (ξ₂ - 1) = (ξ₃ ^ (n + 1) - 1) / (ξ₃ - 1)) :
    ξ₂ ∈ Gamma32 ∧ ξ₃ ∈ Gamma32 := by
  let A₀ : ℂ := -ξ₂ * ξ₃
  let B₀ : ℂ := ξ₂ * ξ₃ - 1
  have hA₀ : A₀ ≠ 0 := by dsimp [A₀]; rw [neg_mul]; exact neg_ne_zero.mpr (mul_ne_zero hξ₂0 hξ₃0)
  have hP0 : threeTermRecSeq A₀ B₀ 3 2 (n - 1) = 0 :=
    (threeTermRecSeq_kab1_eq_zero_iff (by omega) hξ₂1 hξ₃1 hne hsum).mpr heq
  by_cases hB₀ : B₀ = 0
  · have hprod : ξ₂ * ξ₃ = 1 := sub_eq_zero.mp hB₀
    have hmem_C1 : ∀ w : ℂ, w ^ 2 + w + 1 = 0 → w ∈ C1 := fun w hw ↦ by
      have hw3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw
      have hnorm : ‖w‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg w) (by decide : 3 ≠ 0)).mp
        (by rw [← norm_pow, hw3, norm_one])
      have hw_star : starRingEnd ℂ w = w ^ 2 := by
        have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; exact one_ne_zero)
        have h1 : w * starRingEnd ℂ w = 1 := by simpa [hnorm] using Complex.mul_conj' w
        exact mul_left_cancel₀ hw_ne (by rw [h1, ← pow_succ', hw3])
      have hre : w.re = -1 / 2 := by
        have hsum_conj : w + starRingEnd ℂ w = -1 := by rw [hw_star]; linear_combination hw
        have hre_eq := congrArg Complex.re hsum_conj
        simp only [Complex.add_re, Complex.conj_re, Complex.neg_re, Complex.one_re] at hre_eq
        linarith
      exact mem_C1_iff.mpr ⟨hnorm, hre.le⟩
    rw [mem_Gamma32_iff, mem_Gamma32_iff]
    exact ⟨Or.inl (hmem_C1 ξ₂ (by linear_combination ξ₂ * hsum - hprod)),
      Or.inl (hmem_C1 ξ₃ (by linear_combination ξ₃ * hsum - hprod))⟩
  · have hm_ne : n - 1 ≠ 1 := by omega
    obtain ⟨ζ, hζ3⟩ := IsAlgClosed.exists_pow_nat_eq A₀ (by norm_num : 0 < 3)
    have hζ0 : ζ ≠ 0 := fun h0 ↦ hA₀ (by rw [h0, zero_pow (by norm_num)] at hζ3; exact hζ3.symm)
    let w₀ : ℂ := B₀ / ζ ^ 2
    have hw₀ : w₀ ≠ 0 := div_ne_zero hB₀ (pow_ne_zero 2 hζ0)
    have hsc := threeTermRecSeq_const_scale (B := B₀) hζ0 hζ3 2 (n - 1)
    rw [hP0] at hsc
    have hP1 : threeTermRecSeq (1 : ℂ) w₀ 3 2 (n - 1) = 0 :=
      (mul_eq_zero.mp hsc.symm).resolve_left (pow_ne_zero _ hζ0)
    rw [threeTermRecSeq_one_three_two_eq w₀ hm_ne] at hP1
    have hroot : ((H32 (n - 1)).map Complex.ofRealHom).IsRoot (w₀ ^ 3) :=
      (mul_eq_zero.mp hP1).resolve_left (pow_ne_zero _ hw₀)
    obtain ⟨φ, hφ, htrig_eq⟩ := H32_complex_root_eq_ofReal_trig32 hm_ne hroot
    set c : ℝ := Real.cos φ; set R : ℝ := (2 * c) ^ (1 / 3 : ℝ)
    set w : ℝ := (1 - 4 * c ^ 2) / R ^ 2
    obtain ⟨⟨hc0, _⟩, _⟩ := cos_bounds_on_pi_div_three_to_two hφ
    have hR_pos : 0 < R := Real.rpow_pos_of_pos (by linarith) _
    have hR3 : R ^ 3 = 2 * c := rpow_one_div_three_pow_three (by linarith)
    have hw_pos : 0 < w := div_pos (by nlinarith) (sq_pos_of_pos hR_pos)
    have hw3_real : w ^ 3 = trig32 (2 * φ) := by
      dsimp [w]
      rw [trig32_eq_of_cos, div_pow, ← pow_mul, show 2 * 3 = 3 * 2 by rfl, pow_mul, hR3]
      congr 1 <;> ring
    have hw3 : (w : ℂ) ^ 3 = (trig32 (2 * φ) : ℂ) := by exact_mod_cast hw3_real
    have hratio_eq : B₀ ^ 3 / A₀ ^ 2 = (w : ℂ) ^ 3 := by
      calc B₀ ^ 3 / A₀ ^ 2 = (B₀ / ζ ^ 2) ^ 3 := by
            rw [div_pow, ← pow_mul, show 2 * 3 = 3 * 2 by rfl, pow_mul, hζ3]
        _ = w₀ ^ 3 := rfl
        _ = (w : ℂ) ^ 3 := by rw [htrig_eq, hw3]
    let ζ₀ : ℂ := (w : ℂ) * A₀ / B₀
    have hζ₀_ne : ζ₀ ≠ 0 :=
      div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hw_pos.ne') hA₀) hB₀
    have hζ₀3 : ζ₀ ^ 3 = A₀ := by
      dsimp [ζ₀]; rw [div_pow, mul_pow, ← hratio_eq]; field_simp [hA₀, hB₀]
    have hQ_eq : (X - C ζ₀) * (X - C (ζ₀ / ξ₂)) * (X - C (ζ₀ / ξ₃)) =
        X ^ 3 + C (w : ℂ) * X ^ 2 + 1 := by
      have hc0_eq : -(ζ₀ * (ζ₀ / ξ₂) * (ζ₀ / ξ₃)) = 1 := by
        have h3 : ζ₀ ^ 3 = -ξ₂ * ξ₃ := hζ₀3
        field_simp [hξ₂0, hξ₃0]; linear_combination -h3
      have hc1_eq : ζ₀ * (ζ₀ / ξ₂) + ζ₀ * (ζ₀ / ξ₃) + (ζ₀ / ξ₂) * (ζ₀ / ξ₃) = 0 := by
        field_simp [hξ₂0, hξ₃0]; linear_combination ζ₀ ^ 2 * hsum
      have hc2_eq : -(ζ₀ + ζ₀ / ξ₂ + ζ₀ / ξ₃) = (w : ℂ) := by
        have hmul : ζ₀ * B₀ / A₀ = (w : ℂ) := by dsimp [ζ₀]; field_simp [hA₀, hB₀]
        have hid2 : -(ζ₀ + ζ₀ / ξ₂ + ζ₀ / ξ₃) = ζ₀ * B₀ / A₀ := by
          have hξ₃_eq : ξ₃ = -1 - ξ₂ := by linear_combination hsum
          dsimp [A₀, B₀]; field_simp [hξ₂0, hξ₃0]; rw [hξ₃_eq]; ring
        rw [hid2, hmul]
      calc (X - C ζ₀) * (X - C (ζ₀ / ξ₂)) * (X - C (ζ₀ / ξ₃))
          = X ^ 3 + C (-(ζ₀ + ζ₀ / ξ₂ + ζ₀ / ξ₃)) * X ^ 2 +
              C (ζ₀ * (ζ₀ / ξ₂) + ζ₀ * (ζ₀ / ξ₃) + (ζ₀ / ξ₂) * (ζ₀ / ξ₃)) * X +
              C (-(ζ₀ * (ζ₀ / ξ₂) * (ζ₀ / ξ₃))) := by simp only [map_neg, map_add, map_mul]; ring
        _ = X ^ 3 + C (w : ℂ) * X ^ 2 + 1 := by
            rw [hc0_eq, hc1_eq, hc2_eq, map_zero, zero_mul, add_zero, map_one]
    obtain ⟨hcub, -, -, hr_mem⟩ := cubic_factorization_trig32 hφ
    set r₁ : ℂ := (R : ℂ) * Complex.exp (-Complex.I * φ)
    set r₂ : ℂ := (R : ℂ) * Complex.exp (Complex.I * φ); set r₃ : ℂ := -((R : ℂ)⁻¹ ^ 2)
    have hpoly : (X - C ζ₀) * (X - C (ζ₀ / ξ₂)) * (X - C (ζ₀ / ξ₃)) =
        (X - C r₁) * (X - C r₂) * (X - C r₃) := hQ_eq.trans hcub.symm
    have heval_mem : ∀ z : ℂ,
        ((X - C ζ₀) * (X - C (ζ₀ / ξ₂)) * (X - C (ζ₀ / ξ₃))).eval z = 0 →
        z = r₁ ∨ z = r₂ ∨ z = r₃ := fun z hz ↦ by
      rw [hpoly] at hz
      simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero] at hz
      rcases hz with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have hζ₀_mem := heval_mem ζ₀ (by simp)
    have hrat_mem : ∀ {ξ : ℂ}, ξ ≠ 0 → ξ ≠ 1 → ζ₀ / ξ = r₁ ∨ ζ₀ / ξ = r₂ ∨ ζ₀ / ξ = r₃ →
        ξ ∈ Gamma32 := fun {ξ} hξ0 hξ1 hmem ↦ by
      have hne_root : ζ₀ ≠ ζ₀ / ξ := fun he ↦ hξ1 (mul_left_cancel₀ hζ₀_ne
        (by rw [mul_one, ← (div_eq_iff hξ0).mp he.symm]))
      rw [show ξ = ζ₀ / (ζ₀ / ξ) by field_simp [hξ0], mem_Gamma32_iff]
      rcases hζ₀_mem with h1 | h1 | h1 <;> rcases hmem with h2 | h2 | h2
      · exact absurd (h1.trans h2.symm) hne_root
      · rw [h2, h1]; exact Or.inl hr_mem.1
      · rw [h2, h1]; exact Or.inr (Or.inl hr_mem.2.2.1)
      · rw [h2, h1]; exact Or.inl hr_mem.2.1
      · exact absurd (h1.trans h2.symm) hne_root
      · rw [h2, h1]; exact Or.inr (Or.inl hr_mem.2.2.2.1)
      · rw [h2, h1]; exact Or.inr (Or.inr hr_mem.2.2.2.2.1)
      · rw [h2, h1]; exact Or.inr (Or.inr hr_mem.2.2.2.2.2)
      · exact absurd (h1.trans h2.symm) hne_root
    exact ⟨hrat_mem hξ₂0 hξ₂1 (heval_mem (ζ₀ / ξ₂) (by simp)),
      hrat_mem hξ₃0 hξ₃1 (heval_mem (ζ₀ / ξ₃) (by simp))⟩

private lemma H32_trig32_root_in_subinterval {a b : ℝ} (ha : Real.pi / 3 ≤ a) (hab : a < b)
    (hb : b ≤ Real.pi / 2) :
    ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      ∃ φ ∈ Set.Ioo a b, (H32 (n - 1)).eval (trig32 (2 * φ)) = 0 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  refine ⟨max 10 (Nat.ceil (2 * Real.pi / (b - a)) + 1), le_trans (by decide) (le_max_left _ _), ?_⟩
  intro n hn
  have hn10 : 10 ≤ n := le_trans (le_max_left _ _) hn
  have hn_ceil : Nat.ceil (2 * Real.pi / (b - a)) + 1 ≤ n := le_trans (le_max_right _ _) hn
  set m : ℕ := n - 1
  have hpi_lt : 2 * Real.pi / (b - a) < ((m + 2 : ℕ) : ℝ) := by
    have h1 : 2 * Real.pi / (b - a) ≤ Nat.ceil (2 * Real.pi / (b - a)) := Nat.le_ceil _
    have h2 : (Nat.ceil (2 * Real.pi / (b - a)) : ℝ) < (n : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (2 * Real.pi / (b - a)) < n)
    linarith [(by exact_mod_cast (by omega : n < m + 2) : (n : ℝ) < ((m + 2 : ℕ) : ℝ))]
  have hm_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
  let u : ℝ := a * ((m + 2 : ℕ) : ℝ) / Real.pi
  let v : ℝ := b * ((m + 2 : ℕ) : ℝ) / Real.pi - 1
  have hu_pos : 0 < u := div_pos (mul_pos (lt_of_lt_of_le (by positivity) ha) hm_pos) Real.pi_pos
  have huv : 1 < v - u := by
    have hdiff : v - u = (b - a) * ((m + 2 : ℕ) : ℝ) / Real.pi - 1 := by dsimp [u, v]; ring
    have h2 : 2 < (b - a) * ((m + 2 : ℕ) : ℝ) / Real.pi := by
      rw [lt_div_iff₀ Real.pi_pos]
      have hmul := mul_lt_mul_of_pos_left hpi_lt hba
      rw [mul_div_cancel₀ _ hba.ne'] at hmul; linarith
    linarith
  let k : ℕ := Nat.floor u + 1
  have hu_lt_k : u < (k : ℝ) := by dsimp [k]; push_cast; exact Nat.lt_floor_add_one u
  have hk_le_u1 : (k : ℝ) ≤ u + 1 := by dsimp [k]; push_cast; linarith [Nat.floor_le hu_pos.le]
  have hk1_lt_v1 : ((k + 1 : ℕ) : ℝ) < b * ((m + 2 : ℕ) : ℝ) / Real.pi := by
    exact_mod_cast (by dsimp [v] at huv; linarith : (k : ℝ) + 1 < b * ((m + 2 : ℕ) : ℝ) / Real.pi)
  have hk1_gt_div : (m + 2) / 3 < k := by
    have h1 : ((m + 2 : ℕ) : ℝ) / 3 ≤ u := by
      dsimp [u]; rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; nlinarith [ha, Real.pi_pos]
    have h3 : m + 2 < 3 * k := by exact_mod_cast (by linarith : ((m + 2 : ℕ) : ℝ) < 3 * (k : ℝ))
    omega
  have hk2_lt : 2 * (k + 1) < m + 2 := by
    have h1 : b * ((m + 2 : ℕ) : ℝ) / Real.pi ≤ ((m + 2 : ℕ) : ℝ) / 2 := by
      rw [div_le_div_iff₀ Real.pi_pos (by norm_num)]; nlinarith [hb, Real.pi_pos]
    exact_mod_cast (by linarith : 2 * ((k + 1 : ℕ) : ℝ) < ((m + 2 : ℕ) : ℝ))
  let φ₁ : ℝ := (k : ℝ) * Real.pi / ((m + 2 : ℕ) : ℝ)
  let φ₂ : ℝ := ((k + 1 : ℕ) : ℝ) * Real.pi / ((m + 2 : ℕ) : ℝ)
  have hφ_lt : φ₁ < φ₂ := div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_self k) Real.pi_pos) hm_pos
  have ha_lt_φ1 : a < φ₁ := by
    dsimp [φ₁]; rw [lt_div_iff₀ hm_pos]
    have := mul_lt_mul_of_pos_right hu_lt_k Real.pi_pos
    dsimp [u] at this; rwa [div_mul_cancel₀ _ Real.pi_pos.ne'] at this
  have hφ2_lt_b : φ₂ < b := by
    dsimp [φ₂]; rw [div_lt_iff₀ hm_pos]
    have := mul_lt_mul_of_pos_right hk1_lt_v1 Real.pi_pos
    rwa [div_mul_cancel₀ _ Real.pi_pos.ne'] at this
  have hs1 := H32_eval_trig32_sample_sign (n := m) (k := k) (by omega) hk1_gt_div (by omega)
  have hs2 := H32_eval_trig32_sample_sign (n := m) (k := k + 1) (by omega) (by omega) hk2_lt
  have hcont_trig : ContinuousOn (fun φ ↦ trig32 (2 * φ)) (Set.Icc φ₁ φ₂) := by
    rw [show (fun φ ↦ trig32 (2 * φ)) =
        fun φ ↦ -(2 * Real.cos (2 * φ) + 1) ^ 3 / (2 * Real.cos (2 * φ) + 2) from
      funext (fun φ ↦ trig32_def (2 * φ))]
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun φ hφ ↦ ?_
    obtain ⟨⟨hc0, _⟩, _⟩ := cos_bounds_on_pi_div_three_to_two
      ⟨hs1.1.1.trans_le hφ.1, hφ.2.trans_lt hs2.1.2⟩
    rw [Real.cos_two_mul]; linarith [sq_pos_of_pos hc0]
  let f : ℝ → ℝ := fun φ ↦ (-1 : ℝ) ^ (k + 1) * (H32 m).eval (trig32 (2 * φ))
  have hf_cont : ContinuousOn f (Set.Icc φ₁ φ₂) :=
    continuous_const.continuousOn.mul ((H32 m).continuous.comp_continuousOn hcont_trig)
  have hf2 : f φ₂ < 0 := by
    have hs2' := hs2.2
    have hpow : (-1 : ℝ) ^ (k + 1 + 1) = -((-1 : ℝ) ^ (k + 1)) := by rw [pow_succ]; ring
    dsimp [f]; rw [hpow] at hs2'; linarith
  obtain ⟨φ, hφ_Ioo, hφ_eq⟩ :=
    intermediate_value_Ioo' hφ_lt.le hf_cont (⟨hf2, hs1.2⟩ : (0 : ℝ) ∈ Set.Ioo (f φ₂) (f φ₁))
  have hmul0 : (-1 : ℝ) ^ (k + 1) * (H32 m).eval (trig32 (2 * φ)) = 0 := hφ_eq
  exact ⟨φ, ⟨ha_lt_φ1.trans hφ_Ioo.1, hφ_Ioo.2.trans hφ2_lt_b⟩,
    (mul_eq_zero.mp hmul0).resolve_left (pow_ne_zero (k + 1) (neg_ne_zero.mpr one_ne_zero))⟩

private lemma kab1_witness_of_cubic {n : ℕ} (hn : 3 ≤ n) {φ : ℝ}
    (hφ : φ ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2))
    (heval : (H32 (n - 1)).eval (trig32 (2 * φ)) = 0) {a b c : ℂ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hcub : (X - C a) * (X - C b) * (X - C c) =
      X ^ 3 + C (((1 - 4 * Real.cos φ ^ 2) / ((2 * Real.cos φ) ^ (1 / 3 : ℝ)) ^ 2 : ℝ) : ℂ) *
        X ^ 2 + 1) :
    let ξ₂ : ℂ := a / b
    let ξ₃ : ℂ := a / c
    ξ₂ ≠ 0 ∧ ξ₃ ≠ 0 ∧ ξ₂ ≠ 1 ∧ ξ₃ ≠ 1 ∧ ξ₂ ≠ ξ₃ ∧ ξ₂ + ξ₃ + 1 = 0 ∧
      (ξ₂ ^ (n + 1) - 1) / (ξ₂ - 1) = (ξ₃ ^ (n + 1) - 1) / (ξ₃ - 1) := by
  obtain ⟨⟨hc0, _⟩, _⟩ := cos_bounds_on_pi_div_three_to_two hφ
  set cφ : ℝ := Real.cos φ
  set R : ℝ := (2 * cφ) ^ (1 / 3 : ℝ)
  set w : ℝ := (1 - 4 * cφ ^ 2) / R ^ 2
  have hR3 : R ^ 3 = 2 * cφ := rpow_one_div_three_pow_three (by linarith)
  have hw3 : w ^ 3 = trig32 (2 * φ) := by
    dsimp [w]; rw [trig32_eq_of_cos, div_pow, ← pow_mul, show 2 * 3 = 3 * 2 by rfl, pow_mul, hR3]
    congr 1 <;> ring
  have hpoly_exp : (X - C a) * (X - C b) * (X - C c) =
      X ^ 3 + C (-(a + b + c)) * X ^ 2 + C (a * b + a * c + b * c) * X + C (-(a * b * c)) := by
    simp only [map_neg, map_add, map_mul]; ring
  rw [hpoly_exp] at hcub
  have hcoeff0 : a * b * c = -1 := by
    have h := congrArg (fun p : ℂ[X] ↦ p.coeff 0) hcub
    simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C, coeff_one] at h
    norm_num at h; linear_combination -h
  have hcoeff1 : a * b + a * c + b * c = 0 := by
    have h := congrArg (fun p : ℂ[X] ↦ p.coeff 1) hcub
    simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C, coeff_one] at h
    norm_num at h; exact h
  have ha0 : a ≠ 0 := fun h0 ↦ by rw [h0, zero_mul, zero_mul] at hcoeff0; norm_num at hcoeff0
  have hb0 : b ≠ 0 := fun h0 ↦ by rw [h0, mul_zero, zero_mul] at hcoeff0; norm_num at hcoeff0
  have hc0' : c ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hcoeff0; norm_num at hcoeff0
  let ξ₂ : ℂ := a / b
  let ξ₃ : ℂ := a / c
  have hξ₂1 : ξ₂ ≠ 1 := fun h ↦ hab ((div_eq_one_iff_eq hb0).mp h)
  have hξ₃1 : ξ₃ ≠ 1 := fun h ↦ hac ((div_eq_one_iff_eq hc0').mp h)
  have hne : ξ₂ ≠ ξ₃ := fun h ↦ by
    dsimp [ξ₂, ξ₃] at h; rw [div_eq_div_iff hb0 hc0'] at h
    exact hbc (mul_left_cancel₀ ha0 h).symm
  have hsum : ξ₂ + ξ₃ + 1 = 0 := by
    dsimp [ξ₂, ξ₃]; field_simp [hb0, hc0']; linear_combination hcoeff1
  have hbc_inv : (b * c)⁻¹ = -a :=
    inv_eq_of_mul_eq_one_right (by linear_combination -hcoeff0)
  have hA₀ : -ξ₂ * ξ₃ = a ^ 3 := by
    calc -ξ₂ * ξ₃ = -(a ^ 2) * (b * c)⁻¹ := by dsimp [ξ₂, ξ₃]; ring
      _ = a ^ 3 := by rw [hbc_inv]; ring
  have hB₀ : ξ₂ * ξ₃ - 1 = (w : ℂ) * a ^ 2 := by
    have ha_root : a ^ 3 + (w : ℂ) * a ^ 2 + 1 = 0 := by
      have ha_eval := congrArg (Polynomial.eval a) hcub
      have hL : (X ^ 3 + C (-(a + b + c)) * X ^ 2 + C (a * b + a * c + b * c) * X +
          C (-(a * b * c))).eval a = 0 := by rw [← hpoly_exp]; simp
      rw [hL] at ha_eval
      simp only [eval_add, eval_pow, eval_X, eval_mul, eval_C, eval_one] at ha_eval
      exact ha_eval.symm
    linear_combination -hA₀ - ha_root
  have hP0 : threeTermRecSeq (-ξ₂ * ξ₃) (ξ₂ * ξ₃ - 1) 3 2 (n - 1) = 0 := by
    rw [hA₀, hB₀, threeTermRecSeq_const_scale (A := a ^ 3) (B := (w : ℂ) * a ^ 2)
      (ζ := a) ha0 rfl 2 (n - 1), mul_div_cancel_right₀ _ (pow_ne_zero 2 ha0),
      threeTermRecSeq_one_three_two_eq (w : ℂ) (by omega),
      show ((w : ℂ) ^ 3) = ((w ^ 3 : ℝ) : ℂ) from (Complex.ofReal_pow w 3).symm,
      eval_map_ofRealHom, hw3, heval, Complex.ofReal_zero, mul_zero, mul_zero]
  refine ⟨div_ne_zero ha0 hb0, div_ne_zero ha0 hc0', hξ₂1, hξ₃1, hne, hsum,
    (threeTermRecSeq_kab1_eq_zero_iff (by omega) hξ₂1 hξ₃1 hne hsum).mp hP0⟩

private lemma exists_subinterval_of_continuousAt {φ₀ : ℝ}
    (hφ₀ : φ₀ ∈ Set.Icc (Real.pi / 3) (Real.pi / 2)) {γ : ℝ → ℂ} {z : ℂ}
    (hcont : ContinuousAt γ φ₀) (hval : γ φ₀ = z) {ε : ℝ} (hε : 0 < ε) :
    ∃ a b : ℝ, Real.pi / 3 ≤ a ∧ a < b ∧ b ≤ Real.pi / 2 ∧
      ∀ φ ∈ Set.Ioo a b, dist (γ φ) z < ε := by
  obtain ⟨δ, hδ_pos, hδ⟩ := (Metric.continuousAt_iff.mp hcont) ε hε
  refine ⟨max (Real.pi / 3) (φ₀ - δ), min (Real.pi / 2) (φ₀ + δ), le_max_left _ _,
    lt_min (max_lt (by linarith [Real.pi_pos]) (by linarith [hφ₀.2]))
      (max_lt (by linarith [hφ₀.1]) (by linarith)),
    min_le_left _ _, fun φ hφ ↦ ?_⟩
  have hdist : dist φ φ₀ < δ := by
    rw [Real.dist_eq, abs_sub_lt_iff]
    exact ⟨by linarith [hφ.2, min_le_right (Real.pi / 2) (φ₀ + δ)],
      by linarith [hφ.1, le_max_right (Real.pi / 3) (φ₀ - δ)]⟩
  simpa [hval] using hδ hdist

private lemma lemma_kab1_dense_of_curve {z : ℂ} {ε : ℝ} (hε : 0 < ε) {γ : ℝ → ℂ} {φ₀ : ℝ}
    (hφ₀ : φ₀ ∈ Set.Icc (Real.pi / 3) (Real.pi / 2)) (hcont : ContinuousAt γ φ₀)
    (hval : γ φ₀ = z)
    (hwit : ∀ {n : ℕ} {φ : ℝ}, 3 ≤ n → φ ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2) →
      (H32 (n - 1)).eval (trig32 (2 * φ)) = 0 →
      ∃ ξ₂ ξ₃ : ℂ, ξ₂ ≠ 0 ∧ ξ₃ ≠ 0 ∧ ξ₂ ≠ 1 ∧ ξ₃ ≠ 1 ∧ ξ₂ ≠ ξ₃ ∧ ξ₂ + ξ₃ + 1 = 0 ∧
        (ξ₂ ^ (n + 1) - 1) / (ξ₂ - 1) = (ξ₃ ^ (n + 1) - 1) / (ξ₃ - 1) ∧ ξ₂ = γ φ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ ξ₂ ξ₃ : ℂ,
      ξ₂ ≠ 0 ∧ ξ₃ ≠ 0 ∧ ξ₂ ≠ 1 ∧ ξ₃ ≠ 1 ∧ ξ₂ ≠ ξ₃ ∧ ξ₂ + ξ₃ + 1 = 0 ∧
        (ξ₂ ^ (n + 1) - 1) / (ξ₂ - 1) = (ξ₃ ^ (n + 1) - 1) / (ξ₃ - 1) ∧ dist ξ₂ z < ε := by
  obtain ⟨a, b, ha, hab, hb, hdist⟩ := exists_subinterval_of_continuousAt hφ₀ hcont hval hε
  obtain ⟨N, hN3, hN⟩ := H32_trig32_root_in_subinterval ha hab hb
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨φ, hφ_ab, heval⟩ := hN n hn
  obtain ⟨ξ₂, ξ₃, h1, h2, h3, h4, h5, h6, h7, hξ₂_eq⟩ :=
    hwit (le_trans hN3 hn) ⟨ha.trans_lt hφ_ab.1, hφ_ab.2.trans_le hb⟩ heval
  exact ⟨ξ₂, ξ₃, h1, h2, h3, h4, h5, h6, h7, hξ₂_eq ▸ hdist φ hφ_ab⟩

private noncomputable def γ1p (φ : ℝ) : ℂ := Complex.exp ((2 * φ : ℝ) * Complex.I)
private noncomputable def γ1m (φ : ℝ) : ℂ := Complex.exp ((-2 * φ : ℝ) * Complex.I)
private noncomputable def γ2p (φ : ℝ) : ℂ :=
  -((2 * Real.cos φ : ℝ) : ℂ) * Complex.exp (Complex.I * φ)
private noncomputable def γ2m (φ : ℝ) : ℂ :=
  -((2 * Real.cos φ : ℝ) : ℂ) * Complex.exp (-Complex.I * φ)

private lemma mem_C1_param {w : ℂ} (hw : w ∈ C1) :
    ∃ φ₀ ∈ Set.Icc (Real.pi / 3) (Real.pi / 2), γ1p φ₀ = w ∨ γ1m φ₀ = w := by
  rw [mem_C1_iff_coords] at hw
  obtain ⟨hcirc, hre⟩ := hw
  have hre_lb : -1 ≤ w.re := by nlinarith [sq_nonneg w.im]
  let θ : ℝ := Real.arccos w.re
  have hθ_ge : 2 * Real.pi / 3 ≤ θ := by
    have ha12 : Real.arccos (-1 / 2 : ℝ) = 2 * Real.pi / 3 := by
      rw [← cos_two_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
    linarith [Real.strictAntiOn_arccos.antitoneOn ⟨by linarith, by linarith⟩
      (by norm_num : (-1 / 2 : ℝ) ∈ Set.Icc (-1 : ℝ) 1) hre]
  have hθ_le : θ ≤ Real.pi := by
    rw [← Real.arccos_neg_one]
    exact Real.strictAntiOn_arccos.antitoneOn (by norm_num) ⟨by linarith, by linarith⟩ hre_lb
  have hcos_θ : Real.cos θ = w.re := Real.cos_arccos hre_lb (by linarith)
  have hsin_nonneg : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi
    (by linarith [Real.pi_pos]) hθ_le
  have him_sq : w.im ^ 2 = Real.sin θ ^ 2 := by
    have hcs : Real.sin θ ^ 2 + w.re ^ 2 = 1 := by rw [← hcos_θ]; exact Real.sin_sq_add_cos_sq θ
    linarith
  refine ⟨θ / 2, ⟨by linarith, by linarith⟩, ?_⟩
  rcases le_total 0 w.im with him0 | him0
  · left
    have him_eq : Real.sin θ = w.im := by
      nlinarith [sq_nonneg (Real.sin θ - w.im), sq_nonneg (Real.sin θ + w.im)]
    dsimp [γ1p]
    rw [show 2 * (θ / 2) = θ by ring, Complex.exp_ofReal_mul_I, hcos_θ, him_eq]
    exact Complex.re_add_im w
  · right
    have him_eq : -Real.sin θ = w.im := by
      nlinarith [sq_nonneg (Real.sin θ - w.im), sq_nonneg (Real.sin θ + w.im)]
    dsimp [γ1m]
    rw [show -2 * (θ / 2) = -θ by ring, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg,
      hcos_θ]
    apply Complex.ext <;> simp [him_eq]

private lemma mem_C2_param {w : ℂ} (hw : w ∈ C2) :
    ∃ φ₀ ∈ Set.Icc (Real.pi / 3) (Real.pi / 2), γ2p φ₀ = w ∨ γ2m φ₀ = w := by
  rw [mem_C2_iff_coords] at hw
  obtain ⟨hcirc, hre⟩ := hw
  have hw1_le : w.re + 1 ≤ 1 := by nlinarith [sq_nonneg w.im]
  let θ : ℝ := Real.arccos (-(w.re + 1))
  have hθ_ge : 2 * Real.pi / 3 ≤ θ := by
    have ha12 : Real.arccos (-1 / 2 : ℝ) = 2 * Real.pi / 3 := by
      rw [← cos_two_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
    linarith [Real.strictAntiOn_arccos.antitoneOn ⟨by linarith, by linarith⟩
      (by norm_num : (-1 / 2 : ℝ) ∈ Set.Icc (-1 : ℝ) 1) (by linarith : -(w.re + 1) ≤ -1 / 2)]
  have hθ_le : θ ≤ Real.pi := by
    rw [← Real.arccos_neg_one]
    exact Real.strictAntiOn_arccos.antitoneOn (by norm_num)
      ⟨by linarith, by linarith⟩ (by linarith)
  have hcos_θ : Real.cos θ = -(w.re + 1) := Real.cos_arccos (by linarith) (by linarith)
  have hsin_nonneg : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi
    (by linarith [Real.pi_pos]) hθ_le
  have him_sq : w.im ^ 2 = Real.sin θ ^ 2 := by
    have hcs : Real.sin θ ^ 2 + (w.re + 1) ^ 2 = 1 := by
      rw [← neg_sq (w.re + 1), ← hcos_θ]; exact Real.sin_sq_add_cos_sq θ
    linarith
  have hid : ∀ a b : ℝ, -((2 * a : ℝ) : ℂ) * ((a : ℂ) + (b : ℂ) * Complex.I) =
      -1 - (((2 * a ^ 2 - 1 : ℝ) : ℂ) + ((2 * b * a : ℝ) : ℂ) * Complex.I) := fun a b ↦ by
    apply Complex.ext <;> simp [-Complex.ofReal_pow] <;> ring
  have h2p_eq : ∀ α : ℝ, γ2p α = -1 - Complex.exp ((2 * α : ℝ) * Complex.I) := fun α ↦ by
    dsimp [γ2p]
    rw [mul_comm Complex.I _, Complex.exp_ofReal_mul_I, hid, ← Real.cos_two_mul,
      show 2 * Real.sin α * Real.cos α = Real.sin (2 * α) from (Real.sin_two_mul α).symm,
      ← Complex.exp_ofReal_mul_I]
  have h2m_eq : ∀ α : ℝ, γ2m α = -1 - Complex.exp ((-2 * α : ℝ) * Complex.I) := fun α ↦ by
    dsimp [γ2m]
    rw [exp_I_neg_mul_eq, show (Real.cos α : ℂ) - (Real.sin α : ℂ) * Complex.I =
      (Real.cos α : ℂ) + ((-Real.sin α : ℝ) : ℂ) * Complex.I by push_cast; ring, hid,
      ← Real.cos_two_mul, show -2 * α = -(2 * α) by ring, ← Real.cos_neg (2 * α),
      show 2 * (-Real.sin α) * Real.cos α = Real.sin (-(2 * α)) by
        rw [Real.sin_neg, Real.sin_two_mul]; ring,
      ← Complex.exp_ofReal_mul_I]
  refine ⟨θ / 2, ⟨by linarith, by linarith⟩, ?_⟩
  rcases le_total w.im 0 with him0 | him0
  · left
    have him_eq : -Real.sin θ = w.im := by
      nlinarith [sq_nonneg (Real.sin θ - w.im), sq_nonneg (Real.sin θ + w.im)]
    rw [h2p_eq (θ / 2), show 2 * (θ / 2) = θ by ring, Complex.exp_ofReal_mul_I, hcos_θ,
      show Real.sin θ = -w.im by linarith]
    apply Complex.ext <;> simp
  · right
    have him_eq : Real.sin θ = w.im := by
      nlinarith [sq_nonneg (Real.sin θ - w.im), sq_nonneg (Real.sin θ + w.im)]
    rw [h2m_eq (θ / 2), show -2 * (θ / 2) = -θ by ring, Complex.exp_ofReal_mul_I, Real.cos_neg,
      Real.sin_neg, hcos_θ, him_eq]
    apply Complex.ext <;> simp

private lemma kab1_witness_choice {n : ℕ} (hn : 3 ≤ n) {φ : ℝ}
    (hφ : φ ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2))
    (heval : (H32 (n - 1)).eval (trig32 (2 * φ)) = 0) (idx : Fin 6) :
    let target : ℂ :=
      match idx with
      | 0 => γ1p φ | 1 => γ1m φ | 2 => γ2p φ | 3 => γ2m φ | 4 => (γ2p φ)⁻¹ | 5 => (γ2m φ)⁻¹
    ∃ ξ₂ ξ₃ : ℂ, ξ₂ ≠ 0 ∧ ξ₃ ≠ 0 ∧ ξ₂ ≠ 1 ∧ ξ₃ ≠ 1 ∧ ξ₂ ≠ ξ₃ ∧ ξ₂ + ξ₃ + 1 = 0 ∧
      (ξ₂ ^ (n + 1) - 1) / (ξ₂ - 1) = (ξ₃ ^ (n + 1) - 1) / (ξ₃ - 1) ∧ ξ₂ = target := by
  obtain ⟨⟨hc0, _⟩, _⟩ := cos_bounds_on_pi_div_three_to_two hφ
  obtain ⟨hcub, -, hne_r, -⟩ := cubic_factorization_trig32 hφ
  set c := Real.cos φ; set R := (2 * c) ^ (1 / 3 : ℝ)
  set r₁ : ℂ := (R : ℂ) * Complex.exp (-Complex.I * φ)
  set r₂ : ℂ := (R : ℂ) * Complex.exp (Complex.I * φ); set r₃ : ℂ := -((R : ℂ)⁻¹ ^ 2)
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (by linarith) _
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
  have hR3 : (R : ℂ) ^ 3 = 2 * (c : ℂ) := by
    exact_mod_cast rpow_one_div_three_pow_three (by linarith)
  have h21 : r₂ / r₁ = γ1p φ := by
    dsimp [r₁, r₂, γ1p]; rw [mul_div_mul_left _ _ hR_ne, ← Complex.exp_sub]
    congr 1; push_cast; ring
  have h12 : r₁ / r₂ = γ1m φ := by
    dsimp [r₁, r₂, γ1m]; rw [mul_div_mul_left _ _ hR_ne, ← Complex.exp_sub]
    congr 1; push_cast; ring
  have h23 : r₂ / r₃ = γ2p φ := by
    dsimp [r₂, r₃, γ2p]; rw [Complex.ofReal_mul, Complex.ofReal_ofNat, ← hR3]; field_simp [hR_ne]
  have h13 : r₁ / r₃ = γ2m φ := by
    dsimp [r₁, r₃, γ2m]; rw [Complex.ofReal_mul, Complex.ofReal_ofNat, ← hR3]; field_simp [hR_ne]
  fin_cases idx
  · have hw := kab1_witness_of_cubic hn hφ heval hne_r.1.symm hne_r.2.2 hne_r.2.1
      (by rw [← hcub]; ring)
    exact ⟨_, _, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1,
      hw.2.2.2.2.2.2, h21⟩
  · have hw := kab1_witness_of_cubic hn hφ heval hne_r.1 hne_r.2.1 hne_r.2.2 hcub
    exact ⟨_, _, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1,
      hw.2.2.2.2.2.2, h12⟩
  · have hw := kab1_witness_of_cubic hn hφ heval hne_r.2.2 hne_r.1.symm hne_r.2.1.symm
      (by rw [← hcub]; ring)
    exact ⟨_, _, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1,
      hw.2.2.2.2.2.2, h23⟩
  · have hw := kab1_witness_of_cubic hn hφ heval hne_r.2.1 hne_r.1 hne_r.2.2.symm
      (by rw [← hcub]; ring)
    exact ⟨_, _, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1,
      hw.2.2.2.2.2.2, h13⟩
  · have hw := kab1_witness_of_cubic hn hφ heval hne_r.2.2.symm hne_r.2.1.symm hne_r.1.symm
      (by rw [← hcub]; ring)
    exact ⟨_, _, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1,
      hw.2.2.2.2.2.2, by rw [show r₃ / r₂ = (r₂ / r₃)⁻¹ by rw [inv_div], h23]⟩
  · have hw := kab1_witness_of_cubic hn hφ heval hne_r.2.1.symm hne_r.2.2.symm hne_r.1
      (by rw [← hcub]; ring)
    exact ⟨_, _, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1,
      hw.2.2.2.2.2.2, by rw [show r₃ / r₁ = (r₁ / r₃)⁻¹ by rw [inv_div], h13]⟩

/-- Density of solutions to the repaired quotient equation on `Gamma32` as `n → ∞`. -/
theorem lemma_kab1_dense {z : ℂ} (hz : z ∈ Gamma32) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ ξ₂ ξ₃ : ℂ,
      ξ₂ ≠ 0 ∧ ξ₃ ≠ 0 ∧ ξ₂ ≠ 1 ∧ ξ₃ ≠ 1 ∧ ξ₂ ≠ ξ₃ ∧ ξ₂ + ξ₃ + 1 = 0 ∧
        (ξ₂ ^ (n + 1) - 1) / (ξ₂ - 1) = (ξ₃ ^ (n + 1) - 1) / (ξ₃ - 1) ∧ dist ξ₂ z < ε := by
  have hc1p : Continuous γ1p := by unfold γ1p; fun_prop
  have hc1m : Continuous γ1m := by unfold γ1m; fun_prop
  have hc2p : Continuous γ2p := by unfold γ2p; fun_prop
  have hc2m : Continuous γ2m := by unfold γ2m; fun_prop
  rw [mem_Gamma32_iff] at hz
  rcases hz with hz1 | hz2 | hz3
  · obtain ⟨φ₀, hφ₀, hval | hval⟩ := mem_C1_param hz1
    · exact lemma_kab1_dense_of_curve hε hφ₀ hc1p.continuousAt hval (kab1_witness_choice · · · 0)
    · exact lemma_kab1_dense_of_curve hε hφ₀ hc1m.continuousAt hval (kab1_witness_choice · · · 1)
  · obtain ⟨φ₀, hφ₀, hval | hval⟩ := mem_C2_param hz2
    · exact lemma_kab1_dense_of_curve hε hφ₀ hc2p.continuousAt hval (kab1_witness_choice · · · 2)
    · exact lemma_kab1_dense_of_curve hε hφ₀ hc2m.continuousAt hval (kab1_witness_choice · · · 3)
  · have hz_ne : z ≠ 0 := fun h0 ↦ by
      have hre := (mem_C3_iff.mp hz3).1; rw [h0, Complex.zero_re] at hre; norm_num at hre
    have hzinv_ne : z⁻¹ ≠ 0 := inv_ne_zero hz_ne
    obtain ⟨φ₀, hφ₀, hval | hval⟩ := mem_C2_param (inv_mem_C2_of_mem_C3 hz3)
    · exact lemma_kab1_dense_of_curve hε hφ₀ (hc2p.continuousAt.inv₀ (hval ▸ hzinv_ne))
        (by change (γ2p φ₀)⁻¹ = z; rw [hval, inv_inv]) (kab1_witness_choice · · · 4)
    · exact lemma_kab1_dense_of_curve hε hφ₀ (hc2m.continuousAt.inv₀ (hval ▸ hzinv_ne))
        (by change (γ2m φ₀)⁻¹ = z; rw [hval, inv_inv]) (kab1_witness_choice · · · 5)

end Kab1AndDensity

end Papers.arxiv_1910_00278

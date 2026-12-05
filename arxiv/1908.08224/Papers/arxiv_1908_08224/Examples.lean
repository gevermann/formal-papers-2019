module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pallavi U. Shikhare, Kishor D. Kucche, J.
   Vanterler da C. Sousa, "Analysis of Volterra Integrodifferential Equations with Nonlocal and
   Boundary Conditions via Picard Operator", arXiv:1908.08224v1, https://arxiv.org/abs/1908.08224.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1908_08224.DataDependence
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Illustrative Examples (Section 5)

Formalizes Section 5 of Pallavi U. Shikhare, Kishor D. Kucche, and J. Vanterler da C. Sousa,
*Analysis of Volterra Integrodifferential Equations with Nonlocal and Boundary Conditions via
Picard Operator* (`arXiv:1908.08224v1`):

- **Example 5.1** (Eqs. (5.1)–(5.3), `main.tex:459-515`):
  - `example1G`, `example1F`, `example1G_lipschitz`, `example1F_lipschitz`: Lipschitz verification
    with `L_G = (1 + exp (1/10)) / 10` and `L_F = 1 / 100`.
  - `example1_paperContraction_lt_one`: verifies `vidnbcPaperContractionConst < 1` at `γ = 1`
    using the paper's `|∑ c_k| = 2`.
  - `example1_trueContraction_gt_one`: proves `1 < vidnbcContractionConst` at `γ = 1` once the
    mixed-sign coefficients `c = ![1, 1, -1, 0, 1]` are summed via `∑ k, |c k| = 4`.
  - `example1_boundary_and_regularity`: verifies `C^2` regularity and the boundary condition
    Eq. (5.3) (`w'(1) = exp (1/10) * w'(0)`) for `w(t) = exp (t/10)`.
  - `example1_candidate_ode_residual` and `example1_candidate_not_solution`: exact evaluation of
    the Volterra integral for `w(t) = exp (t/10)` showing the `cos` and `sin` terms cancel
    identically and leaving the constant non-zero residual in Eq. (5.1).
- **Example 5.2** (Eqs. (5.4)–(5.6), `main.tex:516-564`):
  - `example2G`, `example2F`, `example2G_lipschitz`, `example2F_lipschitz`: Lipschitz verification
    with `L_G = 1` and `L_F = 1 / 100`.
  - `example2_contraction_lt_one` and `example2_contraction_at_two_gt_one`: proves `q < 1` at
    `γ = 1 / 2` (whereas `q > 1` at the printed value `γ = 2`).
  - `example2_existsUnique`: applies `existsUnique_vidnbcSolution_of_nonneg` at `γ = 1 / 2`.
  - `example2_explicit_solution`: verifies by exact integration that `w(t) = (t + t^2) / 10` is a
    `C^2` solution of Eqs. (5.4)–(5.6) with exact nonlocal sum
    `w(0) + w(0.5) + w(1) + w(1.5) + w(2) = 5 / 4`.

## Source correspondence

- `main.tex` (`arXiv:1908.08224v1`):
  - Section 5, Example 5.1 (Eqs. (5.1)–(5.3), `main.tex:459-515`).
  - Section 5, Example 5.2 (Eqs. (5.4)–(5.6), `main.tex:516-564`).

## Formalization Notes

- See `README.md` (`## Formalization Notes`) for the parameter and arithmetic notes in Section 5
  (mixed-sign weight sum and Eq. (5.1) residual in Example 5.1; `γ = 2` vs. `γ = 1/2` and nonlocal
  sum `1.35` vs. `1.25` in Example 5.2).
-/

namespace Papers.arxiv_1908_08224

open Filter MeasureTheory Set Topology
open scoped BigOperators NNReal

public section

private lemma abs_sin_sub_sin_le (x y : ℝ) : |Real.sin x - Real.sin y| ≤ |x - y| := by
  have hlip : LipschitzWith 1 Real.sin :=
    lipschitzWith_of_nnNorm_deriv_le Real.differentiable_sin fun z ↦ by
      rw [Real.deriv_sin, ← NNReal.coe_le_coe, NNReal.coe_one, coe_nnNorm, Real.norm_eq_abs]
      exact Real.abs_cos_le_one z
  simpa [Real.dist_eq] using hlip.dist_le_mul x y

private lemma abs_cos_sub_cos_le (x y : ℝ) : |Real.cos x - Real.cos y| ≤ |x - y| := by
  have hlip : LipschitzWith 1 Real.cos :=
    lipschitzWith_of_nnNorm_deriv_le Real.differentiable_cos fun z ↦ by
      rw [Real.deriv_cos, nnNorm_neg, ← NNReal.coe_le_coe, NNReal.coe_one, coe_nnNorm,
        Real.norm_eq_abs]
      exact Real.abs_sin_le_one z
  simpa [Real.dist_eq] using hlip.dist_le_mul x y

/-! ### Example 5.1 (Eqs. (5.1)–(5.3), `main.tex:459-515`) -/

/-- Integral kernel `𝒢` in `Example 5.1` (`main.tex:475`). -/
noncomputable def example1G (_t s u v : ℝ) : ℝ :=
  ((1 : ℝ) / 10) * (u - (Real.exp (s / 10) / 10) * Real.sin u +
    (Real.exp (s / 10) / 10) * Real.cos v)

/-- Right-hand side `ℱ` in `Example 5.1` (Eq. (5.1), `main.tex:463, 492`). -/
noncomputable def example1F (_t u v z : ℝ) : ℝ :=
  (527 : ℝ) / 50000 + ((1 : ℝ) / 10) * Real.sin ((1 : ℝ) / 10) -
    Real.cos u / 1000 - Real.sin v / 100 + z / 100

/-- Lipschitz bound for `example1G` on `[0, 1] × [0, 1] × ℝ²` with
`L_𝒢 = (1 + exp (1/10)) / 10` (`main.tex:480-484`). -/
theorem example1G_lipschitz {t s : ℝ} (_ht : t ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1)
    (w₁ w₂ v₁ v₂ : ℝ) :
    |example1G t s w₁ w₂ - example1G t s v₁ v₂| ≤
      ((1 + Real.exp ((1 : ℝ) / 10)) / 10) * (|w₁ - v₁| + |w₂ - v₂|) := by
  have hexp_le : Real.exp (s / 10) ≤ Real.exp ((1 : ℝ) / 10) :=
    Real.exp_le_exp.mpr (by linarith [hs.2])
  have hexp_pos : 0 < Real.exp ((1 : ℝ) / 10) := Real.exp_pos _
  have hsin : |Real.sin w₁ - Real.sin v₁| ≤ |w₁ - v₁| := abs_sin_sub_sin_le w₁ v₁
  have hcos : |Real.cos w₂ - Real.cos v₂| ≤ |w₂ - v₂| := abs_cos_sub_cos_le w₂ v₂
  have hrew : example1G t s w₁ w₂ - example1G t s v₁ v₂ =
      ((1 : ℝ) / 10) * (w₁ - v₁) - (Real.exp (s / 10) / 100) * (Real.sin w₁ - Real.sin v₁) +
        (Real.exp (s / 10) / 100) * (Real.cos w₂ - Real.cos v₂) := by
    dsimp [example1G]
    ring
  rw [hrew]
  calc
    |((1 : ℝ) / 10) * (w₁ - v₁) - (Real.exp (s / 10) / 100) * (Real.sin w₁ - Real.sin v₁) +
        (Real.exp (s / 10) / 100) * (Real.cos w₂ - Real.cos v₂)|
        ≤ |((1 : ℝ) / 10) * (w₁ - v₁) -
            (Real.exp (s / 10) / 100) * (Real.sin w₁ - Real.sin v₁)| +
          |(Real.exp (s / 10) / 100) * (Real.cos w₂ - Real.cos v₂)| := abs_add_le _ _
    _ ≤ (|((1 : ℝ) / 10) * (w₁ - v₁)| +
          |(Real.exp (s / 10) / 100) * (Real.sin w₁ - Real.sin v₁)|) +
          |(Real.exp (s / 10) / 100) * (Real.cos w₂ - Real.cos v₂)| :=
          add_le_add_left (abs_sub _ _) _
    _ = ((1 : ℝ) / 10) * |w₁ - v₁| +
          (Real.exp (s / 10) / 100) * |Real.sin w₁ - Real.sin v₁| +
          (Real.exp (s / 10) / 100) * |Real.cos w₂ - Real.cos v₂| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num),
            abs_of_pos (div_pos (Real.exp_pos _) (by norm_num))]
    _ ≤ ((1 : ℝ) / 10) * |w₁ - v₁| +
          (Real.exp ((1 : ℝ) / 10) / 10) * |w₁ - v₁| +
          (Real.exp ((1 : ℝ) / 10) / 10) * |w₂ - v₂| := by
          have h1 : (Real.exp (s / 10) / 100) * |Real.sin w₁ - Real.sin v₁| ≤
              (Real.exp ((1 : ℝ) / 10) / 10) * |w₁ - v₁| :=
            mul_le_mul (by linarith) hsin (abs_nonneg _) (by positivity)
          have h2 : (Real.exp (s / 10) / 100) * |Real.cos w₂ - Real.cos v₂| ≤
              (Real.exp ((1 : ℝ) / 10) / 10) * |w₂ - v₂| :=
            mul_le_mul (by linarith) hcos (abs_nonneg _) (by positivity)
          linarith
    _ ≤ ((1 + Real.exp ((1 : ℝ) / 10)) / 10) * (|w₁ - v₁| + |w₂ - v₂|) := by
          have hnonneg : 0 ≤ ((1 : ℝ) / 10) * |w₂ - v₂| := by positivity
          linarith

/-- Lipschitz bound for `example1F` on `[0, 1] × ℝ³` with `L_ℱ = 1 / 100`
(`main.tex:499-502`). -/
theorem example1F_lipschitz (t : ℝ) (w₁ w₂ w₃ v₁ v₂ v₃ : ℝ) :
    |example1F t w₁ w₂ w₃ - example1F t v₁ v₂ v₃| ≤
      ((1 : ℝ) / 100) * (|w₁ - v₁| + |w₂ - v₂| + |w₃ - v₃|) := by
  have hcos : |Real.cos w₁ - Real.cos v₁| ≤ |w₁ - v₁| := abs_cos_sub_cos_le w₁ v₁
  have hsin : |Real.sin w₂ - Real.sin v₂| ≤ |w₂ - v₂| := abs_sin_sub_sin_le w₂ v₂
  have hrew : example1F t w₁ w₂ w₃ - example1F t v₁ v₂ v₃ =
      -(Real.cos w₁ - Real.cos v₁) / 1000 - (Real.sin w₂ - Real.sin v₂) / 100 +
        (w₃ - v₃) / 100 := by
    dsimp [example1F]
    ring
  rw [hrew]
  calc
    |-(Real.cos w₁ - Real.cos v₁) / 1000 - (Real.sin w₂ - Real.sin v₂) / 100 +
        (w₃ - v₃) / 100|
        ≤ |-(Real.cos w₁ - Real.cos v₁) / 1000 - (Real.sin w₂ - Real.sin v₂) / 100| +
          |(w₃ - v₃) / 100| := abs_add_le _ _
    _ ≤ (|-(Real.cos w₁ - Real.cos v₁) / 1000| + |(Real.sin w₂ - Real.sin v₂) / 100|) +
          |(w₃ - v₃) / 100| := add_le_add_left (abs_sub _ _) _
    _ = |Real.cos w₁ - Real.cos v₁| / 1000 + |Real.sin w₂ - Real.sin v₂| / 100 +
          |w₃ - v₃| / 100 := by
          rw [abs_div, abs_neg, abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000),
            abs_of_pos (by norm_num : (0 : ℝ) < 100)]
    _ ≤ |w₁ - v₁| / 100 + |w₂ - v₂| / 100 + |w₃ - v₃| / 100 := by
          have hnonneg : 0 ≤ |w₁ - v₁| := abs_nonneg _
          linarith
    _ = ((1 : ℝ) / 100) * (|w₁ - v₁| + |w₂ - v₂| + |w₃ - v₃|) := by ring

private lemma exp_one_tenth_bounds :
    (221 : ℝ) / 200 < Real.exp ((1 : ℝ) / 10) ∧ Real.exp ((1 : ℝ) / 10) < (553 : ℝ) / 500 := by
  have h10 : Real.exp ((1 : ℝ) / 10) ^ 10 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hlo_e := Real.exp_one_gt_d9
  have hhi_e := Real.exp_one_lt_d9
  refine ⟨?_, ?_⟩
  · by_contra hle
    push Not at hle
    have hpow : Real.exp ((1 : ℝ) / 10) ^ 10 ≤ ((221 : ℝ) / 200) ^ 10 :=
      pow_le_pow_left₀ (Real.exp_nonneg _) hle 10
    rw [h10] at hpow
    norm_num at hpow
    linarith
  · by_contra hle
    push Not at hle
    have hpow : ((553 : ℝ) / 500) ^ 10 ≤ Real.exp ((1 : ℝ) / 10) ^ 10 :=
      pow_le_pow_left₀ (by norm_num) hle 10
    rw [h10] at hpow
    norm_num at hpow
    linarith

/-- In `Example 5.1`, the paper's verbatim contraction constant (`main.tex:513`, using
`|∑_{k=1}^5 c_k| = 2` for `c = ![1, 1, -1, 0, 1]`) is strictly less than `1` at `γ = 1`. -/
theorem example1_paperContraction_lt_one :
    vidnbcPaperContractionConst 1 (Real.exp ((1 : ℝ) / 10))
      ((1 : ℝ) / 100) ((1 + Real.exp ((1 : ℝ) / 10)) / 10) 1 ![1, 1, -1, 0, 1] < 1 := by
  obtain ⟨hE_lo, hE_hi⟩ := exp_one_tenth_bounds
  have he_hi := Real.exp_one_lt_d9
  have hsum : ∑ k : Fin 5, (![1, 1, -1, 0, 1] : Fin 5 → ℝ) k = 2 := by
    simp [Fin.sum_univ_five]
    norm_num
  rw [vidnbcPaperContractionConst_def, hsum]
  simp only [mul_one, div_one]
  have hE1_pos : 0 < Real.exp ((1 : ℝ) / 10) - 1 := by linarith
  have hdiv_lt : Real.exp 1 / (Real.exp ((1 : ℝ) / 10) - 1) < (9061 : ℝ) / 350 := by
    rw [div_lt_iff₀ hE1_pos]
    linarith
  have hfac1_lt : ((1 : ℝ) / 100) * (1 + (1 + Real.exp ((1 : ℝ) / 10)) / 10) <
      (6053 : ℝ) / 500000 := by linarith
  have habs23 : |(2 : ℝ) / (1 + 2)| = (2 : ℝ) / 3 := by norm_num
  rw [habs23]
  have hbr_lt : 1 + (1 + (Real.exp ((1 : ℝ) / 10) + Real.exp ((1 : ℝ) / 10) * ((2 : ℝ) / 3))) *
      (Real.exp 1 / (Real.exp ((1 : ℝ) / 10) - 1)) < (7834033 : ℝ) / 105000 := by
    have hcoeff_lt : 1 + (Real.exp ((1 : ℝ) / 10) + Real.exp ((1 : ℝ) / 10) * ((2 : ℝ) / 3)) <
        (853 : ℝ) / 300 := by linarith
    have hprod_lt : (1 + (Real.exp ((1 : ℝ) / 10) + Real.exp ((1 : ℝ) / 10) * ((2 : ℝ) / 3))) *
        (Real.exp 1 / (Real.exp ((1 : ℝ) / 10) - 1)) <
        ((853 : ℝ) / 300) * ((9061 : ℝ) / 350) :=
      mul_lt_mul'' hcoeff_lt hdiv_lt (by positivity) (div_nonneg (Real.exp_nonneg _) hE1_pos.le)
    linarith
  have htot : ((1 : ℝ) / 100) * (1 + (1 + Real.exp ((1 : ℝ) / 10)) / 10) *
      (1 + (1 + (Real.exp ((1 : ℝ) / 10) + Real.exp ((1 : ℝ) / 10) * ((2 : ℝ) / 3))) *
        (Real.exp 1 / (Real.exp ((1 : ℝ) / 10) - 1))) <
      ((6053 : ℝ) / 500000) * ((7834033 : ℝ) / 105000) :=
    mul_lt_mul'' hfac1_lt hbr_lt (by positivity) (by positivity)
  linarith

/-- Because `Example 5.1` uses mixed-sign weights `c = ![1, 1, -1, 0, 1]` with `∑ k, |c k| = 4`,
the true contraction constant `vidnbcContractionConst` at `γ = 1` strictly exceeds `1`. -/
theorem example1_trueContraction_gt_one :
    1 < vidnbcContractionConst 1 (Real.exp ((1 : ℝ) / 10))
      ((1 : ℝ) / 100) ((1 + Real.exp ((1 : ℝ) / 10)) / 10) 1 ![1, 1, -1, 0, 1] := by
  obtain ⟨hE_lo, hE_hi⟩ := exp_one_tenth_bounds
  have he_lo := Real.exp_one_gt_d9
  have hsum : ∑ k : Fin 5, (![1, 1, -1, 0, 1] : Fin 5 → ℝ) k = 2 := by
    simp [Fin.sum_univ_five]
    norm_num
  have habs_sum : ∑ k : Fin 5, |(![1, 1, -1, 0, 1] : Fin 5 → ℝ) k| = 4 := by
    simp [Fin.sum_univ_five]
    norm_num
  rw [vidnbcContractionConst_def, hsum, habs_sum]
  simp only [mul_one, div_one]
  have hE1_pos : 0 < Real.exp ((1 : ℝ) / 10) - 1 := by linarith
  have hdiv_gt : (27182 : ℝ) / 1060 < Real.exp 1 / (Real.exp ((1 : ℝ) / 10) - 1) := by
    rw [lt_div_iff₀ hE1_pos]
    linarith
  have hfac1_gt : (2421 : ℝ) / 200000 <
      ((1 : ℝ) / 100) * (1 + (1 + Real.exp ((1 : ℝ) / 10)) / 10) := by linarith
  have habs3 : |(1 : ℝ) + 2| = 3 := by norm_num
  rw [habs3]
  have hbr_gt : 1 + ((2147 : ℝ) / 600) * ((27182 : ℝ) / 1060) <
      1 + (1 + (Real.exp ((1 : ℝ) / 10) + Real.exp ((1 : ℝ) / 10) * ((4 : ℝ) / 3))) *
        (Real.exp 1 / (Real.exp ((1 : ℝ) / 10) - 1)) := by
    have hcoeff_gt : (2147 : ℝ) / 600 <
        1 + (Real.exp ((1 : ℝ) / 10) + Real.exp ((1 : ℝ) / 10) * ((4 : ℝ) / 3)) := by linarith
    have hprod_gt : ((2147 : ℝ) / 600) * ((27182 : ℝ) / 1060) <
        (1 + (Real.exp ((1 : ℝ) / 10) + Real.exp ((1 : ℝ) / 10) * ((4 : ℝ) / 3))) *
          (Real.exp 1 / (Real.exp ((1 : ℝ) / 10) - 1)) :=
      mul_lt_mul'' hcoeff_gt hdiv_gt (by positivity) (by positivity)
    linarith
  have htot : ((2421 : ℝ) / 200000) * (1 + ((2147 : ℝ) / 600) * ((27182 : ℝ) / 1060)) <
      ((1 : ℝ) / 100) * (1 + (1 + Real.exp ((1 : ℝ) / 10)) / 10) *
        (1 + (1 + (Real.exp ((1 : ℝ) / 10) + Real.exp ((1 : ℝ) / 10) * ((4 : ℝ) / 3))) *
          (Real.exp 1 / (Real.exp ((1 : ℝ) / 10) - 1))) :=
    mul_lt_mul'' hfac1_gt hbr_gt (by positivity) (by positivity)
  linarith

/-- Regularity and exact boundary condition Eq. (5.3) (`w'(1) = exp (1/10) * w'(0)`) for the
candidate function `w(t) = exp (t/10)` in `Example 5.1` (`main.tex:515`). -/
theorem example1_boundary_and_regularity :
    let w : ℝ → ℝ := fun t ↦ Real.exp (t / 10)
    ContDiff ℝ 2 w ∧ vidnbcFirstDeriv 1 w 1 = Real.exp ((1 : ℝ) / 10) * vidnbcFirstDeriv 1 w 0 := by
  intro w
  have hd1 : ∀ t : ℝ, HasDerivAt w (((1 : ℝ) / 10) * Real.exp (t / 10)) t := fun t ↦ by
    simpa [w, Function.comp_def, mul_comm] using
      (Real.hasDerivAt_exp (t / 10)).comp t ((hasDerivAt_id t).div_const 10)
  have hd2 : ∀ t : ℝ, HasDerivAt (fun s ↦ ((1 : ℝ) / 10) * Real.exp (s / 10))
      (((1 : ℝ) / 100) * Real.exp (t / 10)) t := fun t ↦ by
    have h := (hd1 t).const_mul ((1 : ℝ) / 10)
    convert h using 1
    ring
  refine ⟨?_, ?_⟩
  · rw [show (2 : WithTop ℕ∞) = ((1 : ℕ∞) : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hd1 t).differentiableAt, fun htop ↦ absurd htop (by decide), ?_⟩
    have hderiv1 : deriv w = fun s ↦ ((1 : ℝ) / 10) * Real.exp (s / 10) := by
      ext t; exact (hd1 t).deriv
    rw [hderiv1]
    have hcd1 : ContDiff ℝ (((0 : ℕ∞) : WithTop ℕ∞) + 1)
        (fun s ↦ ((1 : ℝ) / 10) * Real.exp (s / 10)) := by
      rw [contDiff_succ_iff_deriv]
      refine ⟨fun t ↦ (hd2 t).differentiableAt, fun htop ↦ absurd htop (by decide), ?_⟩
      have hderiv2 : deriv (fun s ↦ ((1 : ℝ) / 10) * Real.exp (s / 10)) =
          fun t ↦ ((1 : ℝ) / 100) * Real.exp (t / 10) := by
        ext t; exact (hd2 t).deriv
      rw [hderiv2]
      exact contDiff_const.mul (contDiff_zero.mpr
        (continuous_iff_continuousAt.mpr fun s ↦ (hd1 s).continuousAt))
    exact hcd1
  · have hT : (0 : ℝ) < 1 := by norm_num
    have h1 : vidnbcFirstDeriv 1 w 1 = ((1 : ℝ) / 10) * Real.exp ((1 : ℝ) / 10) := by
      rw [vidnbcFirstDeriv_apply]
      exact ((hd1 1).hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc hT 1 ⟨zero_le_one, le_rfl⟩)
    have h0 : vidnbcFirstDeriv 1 w 0 = ((1 : ℝ) / 10) * Real.exp ((0 : ℝ) / 10) := by
      rw [vidnbcFirstDeriv_apply]
      exact ((hd1 0).hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc hT 0 ⟨le_rfl, zero_le_one⟩)
    rw [h1, h0]
    simp only [zero_div, Real.exp_zero]
    ring

/-- Exact residual of the candidate `w(t) = exp (t/10)` in Eq. (5.1) of `Example 5.1`
(`main.tex:463`): the `cos(exp(t/10)) / 1000` and `sin(exp(t/10) / 10) / 100` terms cancel
identically on `[0, 1]`, leaving the constant discrepancy
`(527 / 50000 - 1 / 100 - cos 1 / 1000) + (9 / 100) * sin (1 / 10)` from rounding
`0.01 + cos 1 / 1000` to `0.010540` and printing `(1/10) * sin(1/10)` instead of
`(1/100) * sin(1/10)`. -/
theorem example1_candidate_ode_residual {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let w : ℝ → ℝ := fun x ↦ Real.exp (x / 10)
    vidnbcRHS example1F example1G 1 w t - vidnbcSecondDeriv 1 w t =
      ((527 : ℝ) / 50000 - (1 : ℝ) / 100 - Real.cos 1 / 1000) +
        ((9 : ℝ) / 100) * Real.sin ((1 : ℝ) / 10) := by
  intro w
  have hT : (0 : ℝ) < 1 := by norm_num
  have hd1 : ∀ s : ℝ, HasDerivAt w (((1 : ℝ) / 10) * Real.exp (s / 10)) s := fun s ↦ by
    simpa [w, Function.comp_def, mul_comm] using
      (Real.hasDerivAt_exp (s / 10)).comp s ((hasDerivAt_id s).div_const 10)
  have hd2 : ∀ s : ℝ, HasDerivAt (fun x ↦ ((1 : ℝ) / 10) * Real.exp (x / 10))
      (((1 : ℝ) / 100) * Real.exp (s / 10)) s := fun s ↦ by
    have h := (hd1 s).const_mul ((1 : ℝ) / 10)
    convert h using 1
    ring
  have hd1_within : ∀ s ∈ Icc (0 : ℝ) 1,
      derivWithin w (Icc 0 1) s = ((1 : ℝ) / 10) * Real.exp (s / 10) := fun s hs ↦
    (hd1 s).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hT s hs)
  have hsecond : vidnbcSecondDeriv 1 w t = ((1 : ℝ) / 100) * Real.exp (t / 10) := by
    rw [vidnbcSecondDeriv_apply, derivWithin_congr hd1_within (hd1_within t ht),
      (hd2 t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hT t ht)]
  have hint_eval : (∫ s in (0 : ℝ)..t, example1G t s (w s) (vidnbcFirstDeriv 1 w s)) =
      (Real.exp (t / 10) + Real.cos (Real.exp (t / 10)) / 10 +
        Real.sin (Real.exp (t / 10) / 10)) -
      (1 + Real.cos 1 / 10 + Real.sin ((1 : ℝ) / 10)) := by
    have hcongr : EqOn (fun s ↦ example1G t s (w s) (vidnbcFirstDeriv 1 w s))
        (fun s ↦ ((1 : ℝ) / 10) * (Real.exp (s / 10) -
          (Real.exp (s / 10) / 10) * Real.sin (Real.exp (s / 10)) +
          (Real.exp (s / 10) / 10) * Real.cos (((1 : ℝ) / 10) * Real.exp (s / 10))))
        (uIcc 0 t) := by
      intro s hs
      rw [uIcc_of_le ht.1] at hs
      dsimp [example1G, w]
      rw [vidnbcFirstDeriv_apply, hd1_within s ⟨hs.1, hs.2.trans ht.2⟩]
    rw [intervalIntegral.integral_congr hcongr]
    have hprim : ∀ s ∈ uIcc (0 : ℝ) t,
        HasDerivAt
          (fun r ↦ Real.exp (r / 10) + Real.cos (Real.exp (r / 10)) / 10 +
            Real.sin (Real.exp (r / 10) / 10))
          (((1 : ℝ) / 10) * (Real.exp (s / 10) -
            (Real.exp (s / 10) / 10) * Real.sin (Real.exp (s / 10)) +
            (Real.exp (s / 10) / 10) * Real.cos (((1 : ℝ) / 10) * Real.exp (s / 10)))) s := by
      intro s _
      have h1 : HasDerivAt (fun r ↦ Real.exp (r / 10)) (((1 : ℝ) / 10) * Real.exp (s / 10)) s :=
        hd1 s
      have h2 : HasDerivAt (fun r ↦ Real.cos (Real.exp (r / 10)) / 10)
          ((-Real.sin (Real.exp (s / 10)) * (((1 : ℝ) / 10) * Real.exp (s / 10))) / 10) s :=
        h1.cos.div_const 10
      have h3 : HasDerivAt (fun r ↦ Real.sin (Real.exp (r / 10) / 10))
          (Real.cos (Real.exp (s / 10) / 10) * ((((1 : ℝ) / 10) * Real.exp (s / 10)) / 10)) s :=
        (h1.div_const 10).sin
      convert (h1.add h2).add h3 using 1
      have hcos_eq : Real.cos (Real.exp (s / 10) / 10) =
          Real.cos (((1 : ℝ) / 10) * Real.exp (s / 10)) := by ring_nf
      rw [hcos_eq]
      ring
    have hint_cont : IntervalIntegrable
        (fun s ↦ ((1 : ℝ) / 10) * (Real.exp (s / 10) -
          (Real.exp (s / 10) / 10) * Real.sin (Real.exp (s / 10)) +
          (Real.exp (s / 10) / 10) * Real.cos (((1 : ℝ) / 10) * Real.exp (s / 10))))
        volume 0 t := by
      refine Continuous.intervalIntegrable ?_ 0 t
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hint_cont]
    simp only [zero_div, Real.exp_zero]
  rw [hsecond, vidnbcRHS_apply, hint_eval, vidnbcFirstDeriv_apply, hd1_within t ht]
  dsimp [example1F, w]
  have hsin_eq : Real.sin (((1 : ℝ) / 10) * Real.exp (t / 10)) =
      Real.sin (Real.exp (t / 10) / 10) := by ring_nf
  rw [hsin_eq]
  ring

/-- Because the constant residual in `example1_candidate_ode_residual` is strictly positive,
`w(t) = exp (t/10)` does not satisfy the printed Eq. (5.1) of `Example 5.1`. -/
theorem example1_candidate_not_solution :
    ¬ IsVIDNBCSolution 1 (Real.exp ((1 : ℝ) / 10)) ((31 : ℝ) / 10)
      ![1 / 5, 2 / 5, 3 / 5, 4 / 5, 1] ![1, 1, -1, 0, 1]
      example1F example1G (fun t ↦ Real.exp (t / 10)) := by
  intro h
  have hode := h.2.1 0 ⟨le_rfl, zero_le_one⟩
  have hres := example1_candidate_ode_residual ⟨le_rfl, zero_le_one⟩
  have hzero : ((527 : ℝ) / 50000 - (1 : ℝ) / 100 - Real.cos 1 / 1000) +
      ((9 : ℝ) / 100) * Real.sin ((1 : ℝ) / 10) = 0 := by
    dsimp only at hres
    linarith
  have hsin_lb : (1 : ℝ) / 10 - ((1 : ℝ) / 10) ^ 3 / 6 < Real.sin ((1 : ℝ) / 10) :=
    Real.sin_gt_sub_cube (by norm_num)
  have hcos_ub : Real.cos 1 ≤ 1 := Real.cos_le_one 1
  linarith

/-! ### Example 5.2 (Eqs. (5.4)–(5.6), `main.tex:516-564`) -/

/-- Integral kernel `𝒢` in `Example 5.2` (`main.tex:535`). -/
noncomputable def example2G (_t s u v : ℝ) : ℝ :=
  ((1 + 2 * s) / 10) * Real.sin u + v

/-- Right-hand side `ℱ` in `Example 5.2` (Eq. (5.4), `main.tex:520, 548`). -/
noncomputable def example2F (t u v z : ℝ) : ℝ :=
  (2 : ℝ) / 10 - t ^ 2 / 1000 - (9 - t) / 1000 + Real.cos u / 100 - v / 100 + z / 100

/-- Lipschitz bound for `example2G` on `[0, 2] × [0, 2] × ℝ²` with `L_𝒢 = 1`
(`main.tex:540-541`). -/
theorem example2G_lipschitz {t s : ℝ} (_ht : t ∈ Icc (0 : ℝ) 2) (hs : s ∈ Icc (0 : ℝ) 2)
    (w₁ w₂ v₁ v₂ : ℝ) :
    |example2G t s w₁ w₂ - example2G t s v₁ v₂| ≤ 1 * (|w₁ - v₁| + |w₂ - v₂|) := by
  have hcoeff_nonneg : 0 ≤ (1 + 2 * s) / 10 := by linarith [hs.1]
  have hcoeff_le : (1 + 2 * s) / 10 ≤ 1 := by linarith [hs.2]
  have hsin : |Real.sin w₁ - Real.sin v₁| ≤ |w₁ - v₁| := abs_sin_sub_sin_le w₁ v₁
  have hrew : example2G t s w₁ w₂ - example2G t s v₁ v₂ =
      ((1 + 2 * s) / 10) * (Real.sin w₁ - Real.sin v₁) + (w₂ - v₂) := by
    dsimp [example2G]
    ring
  rw [hrew]
  calc
    |((1 + 2 * s) / 10) * (Real.sin w₁ - Real.sin v₁) + (w₂ - v₂)|
        ≤ |((1 + 2 * s) / 10) * (Real.sin w₁ - Real.sin v₁)| + |w₂ - v₂| := abs_add_le _ _
    _ = ((1 + 2 * s) / 10) * |Real.sin w₁ - Real.sin v₁| + |w₂ - v₂| := by
          rw [abs_mul, abs_of_nonneg hcoeff_nonneg]
    _ ≤ 1 * |w₁ - v₁| + |w₂ - v₂| := by
          have : ((1 + 2 * s) / 10) * |Real.sin w₁ - Real.sin v₁| ≤ 1 * |w₁ - v₁| :=
            mul_le_mul hcoeff_le hsin (abs_nonneg _) zero_le_one
          linarith
    _ = 1 * (|w₁ - v₁| + |w₂ - v₂|) := by ring

/-- Lipschitz bound for `example2F` on `[0, 2] × ℝ³` with `L_ℱ = 1 / 100`
(`main.tex:554-555`). -/
theorem example2F_lipschitz (t w₁ w₂ w₃ v₁ v₂ v₃ : ℝ) :
    |example2F t w₁ w₂ w₃ - example2F t v₁ v₂ v₃| ≤
      ((1 : ℝ) / 100) * (|w₁ - v₁| + |w₂ - v₂| + |w₃ - v₃|) := by
  have hcos : |Real.cos w₁ - Real.cos v₁| ≤ |w₁ - v₁| := abs_cos_sub_cos_le w₁ v₁
  have hrew : example2F t w₁ w₂ w₃ - example2F t v₁ v₂ v₃ =
      (Real.cos w₁ - Real.cos v₁) / 100 - (w₂ - v₂) / 100 + (w₃ - v₃) / 100 := by
    dsimp [example2F]
    ring
  rw [hrew]
  calc
    |(Real.cos w₁ - Real.cos v₁) / 100 - (w₂ - v₂) / 100 + (w₃ - v₃) / 100|
        ≤ |(Real.cos w₁ - Real.cos v₁) / 100 - (w₂ - v₂) / 100| + |(w₃ - v₃) / 100| :=
          abs_add_le _ _
    _ ≤ (|(Real.cos w₁ - Real.cos v₁) / 100| + |(w₂ - v₂) / 100|) + |(w₃ - v₃) / 100| :=
          add_le_add_left (abs_sub _ _) _
    _ = |Real.cos w₁ - Real.cos v₁| / 100 + |w₂ - v₂| / 100 + |w₃ - v₃| / 100 := by
          rw [abs_div, abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 100)]
    _ ≤ |w₁ - v₁| / 100 + |w₂ - v₂| / 100 + |w₃ - v₃| / 100 := by linarith
    _ = ((1 : ℝ) / 100) * (|w₁ - v₁| + |w₂ - v₂| + |w₃ - v₃|) := by ring

/-- In `Example 5.2`, the contraction constant satisfies `q < 1` at `γ = 1 / 2`
(`q = (3 / 50) * (1 + 19 * exp 1 / 4) < 1`). -/
theorem example2_contraction_lt_one :
    vidnbcPaperContractionConst 2 5 ((1 : ℝ) / 100) 1 ((1 : ℝ) / 2) ![1, 1, 1, 1] < 1 := by
  have he := Real.exp_one_lt_three
  have hsum : ∑ k : Fin 4, (![1, 1, 1, 1] : Fin 4 → ℝ) k = 4 := by
    simp [Fin.sum_univ_four]
    norm_num
  have habs : |(4 : ℝ) / (1 + 4)| = (4 : ℝ) / 5 := by norm_num
  rw [vidnbcPaperContractionConst_def, hsum, habs, show ((1 : ℝ) / 2) * 2 = 1 by norm_num]
  linarith

/-- At the printed value `γ = 2` (`main.tex:558`), the contraction constant in `Example 5.2`
strictly exceeds `1` because `exp 4 > 54`. -/
theorem example2_contraction_at_two_gt_one :
    1 < vidnbcPaperContractionConst 2 5 ((1 : ℝ) / 100) 1 2 ![1, 1, 1, 1] := by
  have he_gt := Real.exp_one_gt_d9
  have hexp4 : (54 : ℝ) < Real.exp (2 * 2) := by
    have h4 : Real.exp (2 * 2) = Real.exp 1 ^ 4 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have hsq1 : (7389 : ℝ) / 1000 < Real.exp 1 ^ 2 := by nlinarith
    have hsq2 : (54 : ℝ) < Real.exp 1 ^ 4 := by
      nlinarith [show Real.exp 1 ^ 4 = (Real.exp 1 ^ 2) ^ 2 by ring]
    linarith
  have hsum : ∑ k : Fin 4, (![1, 1, 1, 1] : Fin 4 → ℝ) k = 4 := by
    simp [Fin.sum_univ_four]
    norm_num
  have habs : |(4 : ℝ) / (1 + 4)| = (4 : ℝ) / 5 := by norm_num
  rw [vidnbcPaperContractionConst_def, hsum, habs]
  norm_num at *
  linarith

/-- Existence and uniqueness of a classical `C^2([0, 2], ℝ)` solution to `Example 5.2`
(Eqs. (5.4)–(5.6), `main.tex:564`) via `existsUnique_vidnbcSolution_of_nonneg` at
`γ = 1 / 2`. -/
theorem example2_existsUnique (w₀ : ℝ) :
    ∃ w : ℝ → ℝ,
      IsVIDNBCSolution 2 5 w₀ ![1 / 2, 1, 3 / 2, 2] ![1, 1, 1, 1] example2F example2G w ∧
      ∀ v : ℝ → ℝ,
        IsVIDNBCSolution 2 5 w₀ ![1 / 2, 1, 3 / 2, 2] ![1, 1, 1, 1] example2F example2G v →
        ∀ t ∈ Icc (0 : ℝ) 2, v t = w t := by
  have hF_cont : ContinuousOn
      (fun x : ℝ × ℝ × ℝ × ℝ ↦ example2F x.1 x.2.1 x.2.2.1 x.2.2.2) (Icc 0 2 ×ˢ univ) := by
    dsimp [example2F]
    fun_prop
  have hG_cont : ContinuousOn
      (fun x : ℝ × ℝ × ℝ × ℝ ↦ example2G x.1 x.2.1 x.2.2.1 x.2.2.2)
      (Icc 0 2 ×ˢ Icc 0 2 ×ˢ univ) := by
    dsimp [example2G]
    fun_prop
  exact existsUnique_vidnbcSolution_of_nonneg (by norm_num) (by norm_num) w₀
    (fun k ↦ by fin_cases k <;> norm_num) (fun k ↦ by fin_cases k <;> norm_num)
    hF_cont hG_cont (by norm_num) zero_lt_one (by norm_num)
    (fun t _ ↦ example2F_lipschitz t)
    (fun t ht s hs ↦ example2G_lipschitz ht hs)
    example2_contraction_lt_one

/-- Exact explicit solution of `Example 5.2` (Eqs. (5.4)–(5.6), `main.tex:564`):
`w(t) = (t + t^2) / 10` is a `C^2` solution on `[0, 2]` with exact nonlocal sum
`w(0) + w(0.5) + w(1) + w(1.5) + w(2) = 5 / 4 = 1.25`. -/
theorem example2_explicit_solution :
    IsVIDNBCSolution 2 5 ((5 : ℝ) / 4) ![1 / 2, 1, 3 / 2, 2] ![1, 1, 1, 1] example2F example2G
      (fun t ↦ (t + t ^ 2) / 10) := by
  let w : ℝ → ℝ := fun t ↦ (t + t ^ 2) / 10
  have hd1 : ∀ t : ℝ, HasDerivAt w ((1 + 2 * t) / 10) t := fun t ↦ by
    have h : HasDerivAt (fun x : ℝ ↦ (x + x ^ 2) / 10)
        ((1 + (2 : ℕ) * t ^ (2 - 1) * 1) / 10) t :=
      ((hasDerivAt_id t).add ((hasDerivAt_id t).pow 2)).div_const (10 : ℝ)
    convert h using 1
    ring
  have hd2 : ∀ t : ℝ, HasDerivAt (fun s ↦ (1 + 2 * s) / 10) ((2 : ℝ) / 10) t := fun t ↦ by
    have h : HasDerivAt (fun x : ℝ ↦ (1 + 2 * x) / 10) ((0 + 2 * 1) / 10) t :=
      ((hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).const_mul 2)).div_const (10 : ℝ)
    convert h using 1
    norm_num
  have hT : (0 : ℝ) < 2 := by norm_num
  have hd1_within : ∀ t ∈ Icc (0 : ℝ) 2,
      derivWithin w (Icc 0 2) t = (1 + 2 * t) / 10 := fun t ht ↦
    (hd1 t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hT t ht)
  rw [isVIDNBCSolution_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hcd2 : ContDiff ℝ (2 : ℕ) w := by
      dsimp [w]
      fun_prop
    exact hcd2.contDiffOn
  · intro t ht
    have hsecond : vidnbcSecondDeriv 2 w t = (2 : ℝ) / 10 := by
      rw [vidnbcSecondDeriv_apply, derivWithin_congr hd1_within (hd1_within t ht),
        (hd2 t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hT t ht)]
    have hint_eval : (∫ s in (0 : ℝ)..t, example2G t s (w s) (vidnbcFirstDeriv 2 w s)) =
        1 - Real.cos (w t) + w t := by
      have hcongr : EqOn (fun s ↦ example2G t s (w s) (vidnbcFirstDeriv 2 w s))
          (fun s ↦ ((1 + 2 * s) / 10) * Real.sin (w s) + (1 + 2 * s) / 10) (uIcc 0 t) := by
        intro s hs
        rw [uIcc_of_le ht.1] at hs
        dsimp [example2G]
        rw [vidnbcFirstDeriv_apply, hd1_within s ⟨hs.1, hs.2.trans ht.2⟩]
      rw [intervalIntegral.integral_congr hcongr]
      have hprim : ∀ s ∈ uIcc (0 : ℝ) t,
          HasDerivAt (fun r ↦ -Real.cos (w r) + w r)
            (((1 + 2 * s) / 10) * Real.sin (w s) + (1 + 2 * s) / 10) s := fun s _ ↦ by
        have h1 : HasDerivAt (fun r ↦ -Real.cos (w r))
            (-(-Real.sin (w s) * ((1 + 2 * s) / 10))) s :=
          ((Real.hasDerivAt_cos (w s)).comp s (hd1 s)).neg
        convert h1.add (hd1 s) using 1
        ring
      have hint_cont : IntervalIntegrable
          (fun s ↦ ((1 + 2 * s) / 10) * Real.sin (w s) + (1 + 2 * s) / 10) volume 0 t := by
        refine Continuous.intervalIntegrable ?_ 0 t
        dsimp [w]
        fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hint_cont]
      simp only [w, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_div, Real.cos_zero]
      ring
    rw [hsecond, vidnbcRHS_apply, hint_eval, vidnbcFirstDeriv_apply, hd1_within t ht]
    dsimp [example2F, w]
    ring
  · simp [Fin.sum_univ_four]
    norm_num
  · rw [vidnbcFirstDeriv_apply, hd1_within 2 ⟨by norm_num, le_rfl⟩,
      vidnbcFirstDeriv_apply, hd1_within 0 ⟨le_rfl, by norm_num⟩]
    norm_num

/-- Uniqueness of the explicit solution `w(t) = (t + t^2) / 10` on `[0, 2]` in `Example 5.2`
(`main.tex:564`). -/
theorem example2_explicit_solution_unique {v : ℝ → ℝ}
    (hv : IsVIDNBCSolution 2 5 ((5 : ℝ) / 4) ![1 / 2, 1, 3 / 2, 2] ![1, 1, 1, 1]
      example2F example2G v)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) :
    v t = (t + t ^ 2) / 10 := by
  obtain ⟨w, hw, huniq⟩ := example2_existsUnique ((5 : ℝ) / 4)
  rw [huniq v hv t ht, ← huniq (fun s ↦ (s + s ^ 2) / 10) example2_explicit_solution t ht]

end

end Papers.arxiv_1908_08224

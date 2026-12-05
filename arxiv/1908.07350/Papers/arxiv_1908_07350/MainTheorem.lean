module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alaa H. El-Qadeem, Mohamed A. Mamon, "Upper
   bound of second Hankel determinant of subclass of bi-univalent functions defined by
   subordination", arXiv:1908.07350v1, https://arxiv.org/abs/1908.07350. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1908_07350.Defs

import Papers.arxiv_1908_07350.SchwarzLemmas

/-!
# Main Hankel Determinant Upper Bound for `arXiv:1908.07350v1`

This module formalizes the Section 2 coefficient identities `(2.9)`–`(2.21)`, the tightened
Schur-parameter upper bound `schurHankelBound`, and Theorem 2.1 (`main.tex:230-243`, equations
`(2.1)`–`(2.2)`) for $f \in \mathcal{H}_\Sigma(\tau, \lambda, \delta; \varphi)$.

## Main declarations

- `taylorCoeffZero_comp_three`: third-order Taylor coefficient of a composition `G ∘ ω`.
- `hankelP`, `hankelQ`, `hankelR`: the quantities $P, Q, R$ in `(2.2)` (`main.tex:236-242`).
- `schurHankelBound`: tighter quadratic-in-$c^2$ upper bound in terms of $c = \|c_1\| \in [0, 1]$,
  derived directly via `lemma_1_repaired`.
- `subord_coeff_relations`: coefficient relations `(2.15)`–`(2.21)` and exact expansion of
  `Complex.taylorHankelDet f 2 2`.
- `norm_hankelTwoTwo_le_schur`: bound `‖Complex.taylorHankelDet f 2 2‖ ≤ schurHankelBound ... c`.
- `theorem_1`, `theorem_1_eq`, `theorem_1_of_differentiableOn`: Theorem 2.1
  (`|a₂ a₄ - a₃²| ≤ B₁ |τ|² (P + Q + R)`).

## Source correspondence

- `main.tex` lines 230–487 (Theorem 2.1, equations `(2.1)`–`(2.43)`).

## Formalization notes

- The statement of Theorem 2.1 holds as printed. Inside the intermediate proof, `main.tex:286`
  prints `1 + λ + 2δ` in `(2.14)` instead of `1 + 3λ + 12δ`, `main.tex:313` prints `τ²` in
  `(2.20)`–`(2.21)` instead of `τ³`, `main.tex:331-334` prints `1 + |c₁|²` in `(2.24)` instead of
  `1 - |c₁|²`, and the `T₃ + T₄ < 0` extremal discussion (`main.tex:405-456`) is bypassed because
  `schurHankelBound` yields `theorem_1` directly via elementary termwise inequalities on
  `c ∈ [0, 1]` (see `README.md`).
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_1908_07350

/-! ### Third-order composition Taylor coefficient -/

/-- Third-order origin Taylor coefficient of a composition `G ∘ ω` where `G` is holomorphic on
`Metric.ball (0 : ℂ) 1` and `ω` is a Schwarz map. -/
theorem taylorCoeffZero_comp_three {G ω : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G (Metric.ball 0 1)) (hω : Complex.IsSchwarzMap ω) :
    Complex.taylorCoeffZero (G ∘ ω) 3 =
      Complex.taylorCoeffZero G 1 * Complex.taylorCoeffZero ω 3 +
        2 * Complex.taylorCoeffZero G 2 *
          Complex.taylorCoeffZero ω 1 * Complex.taylorCoeffZero ω 2 +
        Complex.taylorCoeffZero G 3 * Complex.taylorCoeffZero ω 1 ^ 3 := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hG1 := hG.deriv isOpen_ball
  have hG2 := hG1.deriv isOpen_ball
  have hG3 := hG2.deriv isOpen_ball
  have hω1 := hω.differentiableOn.deriv isOpen_ball
  have hω2 := hω1.deriv isOpen_ball
  have hω3 := hω2.deriv isOpen_ball
  have hd : ∀ {F : ℂ → ℂ}, DifferentiableOn ℂ F (Metric.ball 0 1) →
      ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt F (deriv F z) z :=
    fun hF _ hz ↦ (hF.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hdu1 : deriv (G ∘ ω) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ deriv G (ω z) * deriv ω z := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    exact ((hd hG _ (hω.mapsTo hz)).comp z (hd hω.differentiableOn z hz)).deriv
  have hdu2 : deriv (deriv (G ∘ ω)) =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ deriv (deriv G) (ω z) * deriv ω z ^ 2 +
        deriv G (ω z) * deriv (deriv ω) z := by
    filter_upwards [hdu1.eventuallyEq_nhds, isOpen_ball.mem_nhds h0] with z hz_ev hz
    have hL := ((hd hG1 _ (hω.mapsTo hz)).comp z (hd hω.differentiableOn z hz)).mul
      (hd hω1 z hz)
    have hEq : deriv (deriv (G ∘ ω)) z =
        deriv (deriv G) (ω z) * deriv ω z * deriv ω z +
          deriv G (ω z) * deriv (deriv ω) z :=
      hz_ev.deriv_eq.trans hL.deriv
    rw [hEq]
    ring
  have hG2_0 : HasDerivAt (fun z ↦ deriv (deriv G) (ω z))
      (deriv (deriv (deriv G)) (ω 0) * deriv ω 0) 0 :=
    (hd hG2 _ (hω.mapsTo h0)).comp 0 (hd hω.differentiableOn 0 h0)
  have hω1_sq : HasDerivAt (fun z ↦ deriv ω z ^ 2)
      ((2 : ℕ) * deriv ω 0 ^ (2 - 1) * deriv (deriv ω) 0) 0 :=
    (hd hω1 0 h0).pow 2
  have hG1_0 : HasDerivAt (fun z ↦ deriv G (ω z))
      (deriv (deriv G) (ω 0) * deriv ω 0) 0 :=
    (hd hG1 _ (hω.mapsTo h0)).comp 0 (hd hω.differentiableOn 0 h0)
  have hR := (hG2_0.mul hω1_sq).add (hG1_0.mul (hd hω2 0 h0))
  have h3 := hdu2.deriv_eq.trans hR.deriv
  rw [hω.map_zero] at h3
  rw [Complex.taylorCoeffZero_three, Complex.taylorCoeffZero_three, Complex.taylorCoeffZero_three,
    Complex.taylorCoeffZero_two, Complex.taylorCoeffZero_two,
    Complex.taylorCoeffZero_one, Complex.taylorCoeffZero_one]
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, h3]
  norm_num
  ring

/-! ### Quantities $P$, $Q$, $R$ and the Schur-parameter bound -/

/-- The quantity $P$ in Theorem 2.1 (`(2.2)`, `main.tex:236-238`). -/
noncomputable def hankelP (τ : ℂ) (lam δ B₁ B₂ B₃ : ℝ) : ℝ :=
  ‖(B₃ : ℂ) / (((1 + lam + 2 * δ) * (1 + 3 * lam + 12 * δ) : ℝ) : ℂ) -
      (B₁ : ℂ) ^ 3 * τ ^ 2 / (((1 + lam + 2 * δ) ^ 4 : ℝ) : ℂ)‖ +
    B₁ / (1 + 2 * lam + 6 * δ) ^ 2 +
    B₁ ^ 2 * ‖τ‖ / (2 * (1 + lam + 2 * δ) ^ 2 * (1 + 2 * lam + 6 * δ)) +
    (B₁ + 2 * |B₂|) / ((1 + lam + 2 * δ) * (1 + 3 * lam + 12 * δ))

/-- Definitional formula for `hankelP`. -/
theorem hankelP_def (τ : ℂ) (lam δ B₁ B₂ B₃ : ℝ) :
    hankelP τ lam δ B₁ B₂ B₃ =
      ‖(B₃ : ℂ) / (((1 + lam + 2 * δ) * (1 + 3 * lam + 12 * δ) : ℝ) : ℂ) -
          (B₁ : ℂ) ^ 3 * τ ^ 2 / (((1 + lam + 2 * δ) ^ 4 : ℝ) : ℂ)‖ +
        B₁ / (1 + 2 * lam + 6 * δ) ^ 2 +
        B₁ ^ 2 * ‖τ‖ / (2 * (1 + lam + 2 * δ) ^ 2 * (1 + 2 * lam + 6 * δ)) +
        (B₁ + 2 * |B₂|) / ((1 + lam + 2 * δ) * (1 + 3 * lam + 12 * δ)) := by
  rw [hankelP]

/-- The quantity $Q$ in Theorem 2.1 (`(2.2)`, `main.tex:239-240`). -/
noncomputable def hankelQ (τ : ℂ) (lam δ B₁ B₂ : ℝ) : ℝ :=
  (B₁ + 2 * |B₂|) / ((1 + lam + 2 * δ) * (1 + 3 * lam + 12 * δ)) +
    2 * B₁ / (1 + 2 * lam + 6 * δ) ^ 2 +
    B₁ ^ 2 * ‖τ‖ / (2 * (1 + lam + 2 * δ) ^ 2 * (1 + 2 * lam + 6 * δ))

/-- Definitional formula for `hankelQ`. -/
theorem hankelQ_def (τ : ℂ) (lam δ B₁ B₂ : ℝ) :
    hankelQ τ lam δ B₁ B₂ =
      (B₁ + 2 * |B₂|) / ((1 + lam + 2 * δ) * (1 + 3 * lam + 12 * δ)) +
        2 * B₁ / (1 + 2 * lam + 6 * δ) ^ 2 +
        B₁ ^ 2 * ‖τ‖ / (2 * (1 + lam + 2 * δ) ^ 2 * (1 + 2 * lam + 6 * δ)) := by
  rw [hankelQ]

/-- The quantity $R$ in Theorem 2.1 (`(2.2)`, `main.tex:241`). -/
noncomputable def hankelR (lam δ B₁ : ℝ) : ℝ :=
  B₁ / (1 + 2 * lam + 6 * δ) ^ 2

/-- Definitional formula for `hankelR`. -/
theorem hankelR_def (lam δ B₁ : ℝ) :
    hankelR lam δ B₁ = B₁ / (1 + 2 * lam + 6 * δ) ^ 2 := by
  rw [hankelR]

/-- Tighter Schur-parameter upper bound on `‖taylorHankelDet f 2 2‖` for `c = ‖c₁‖ ∈ [0, 1]`. -/
noncomputable def schurHankelBound (τ : ℂ) (lam δ B₁ B₂ B₃ c : ℝ) : ℝ :=
  B₁ * ‖τ‖ ^ 2 *
    (‖(B₃ : ℂ) / (((1 + lam + 2 * δ) * (1 + 3 * lam + 12 * δ) : ℝ) : ℂ) -
        (B₁ : ℂ) ^ 3 * τ ^ 2 / (((1 + lam + 2 * δ) ^ 4 : ℝ) : ℂ)‖ * c ^ 4 +
      B₁ * c * (1 - c ^ 2) / ((1 + lam + 2 * δ) * (1 + 3 * lam + 12 * δ)) +
      c ^ 2 * (1 - c ^ 2) *
        (B₁ ^ 2 * ‖τ‖ / (2 * (1 + lam + 2 * δ) ^ 2 * (1 + 2 * lam + 6 * δ)) +
          2 * |B₂| / ((1 + lam + 2 * δ) * (1 + 3 * lam + 12 * δ))) +
      B₁ * (1 - c ^ 2) ^ 2 / (1 + 2 * lam + 6 * δ) ^ 2)

/-- Definitional formula for `schurHankelBound`. -/
theorem schurHankelBound_def (τ : ℂ) (lam δ B₁ B₂ B₃ c : ℝ) :
    schurHankelBound τ lam δ B₁ B₂ B₃ c =
      B₁ * ‖τ‖ ^ 2 *
        (‖(B₃ : ℂ) / (((1 + lam + 2 * δ) * (1 + 3 * lam + 12 * δ) : ℝ) : ℂ) -
            (B₁ : ℂ) ^ 3 * τ ^ 2 / (((1 + lam + 2 * δ) ^ 4 : ℝ) : ℂ)‖ * c ^ 4 +
          B₁ * c * (1 - c ^ 2) / ((1 + lam + 2 * δ) * (1 + 3 * lam + 12 * δ)) +
          c ^ 2 * (1 - c ^ 2) *
            (B₁ ^ 2 * ‖τ‖ / (2 * (1 + lam + 2 * δ) ^ 2 * (1 + 2 * lam + 6 * δ)) +
              2 * |B₂| / ((1 + lam + 2 * δ) * (1 + 3 * lam + 12 * δ))) +
          B₁ * (1 - c ^ 2) ^ 2 / (1 + 2 * lam + 6 * δ) ^ 2) := by
  rw [schurHankelBound]

/-! ### Coefficient relations `(2.9)`–`(2.21)` and `schurHankelBound` -/

private lemma denom_pos {lam δ : ℝ} (hlam : 1 ≤ lam) (hδ : 0 ≤ δ) :
    0 < 1 + lam + 2 * δ ∧ 0 < 1 + 2 * lam + 6 * δ ∧ 0 < 1 + 3 * lam + 12 * δ :=
  ⟨by linarith, by linarith, by linarith⟩

/-- Coefficient relations `(2.15)`–`(2.21)` (`main.tex:289-316`) for any
`f ∈ IsBiUnivalentSubord τ lam δ φ`, assuming `φ` is differentiable on `Metric.ball 0 1`
with nonzero first Taylor coefficient `B₁`. -/
theorem subord_coeff_relations {τ : ℂ} {lam δ : ℝ} {φ f : ℂ → ℂ}
    (hf : IsBiUnivalentSubord τ lam δ φ f)
    (hφ_diff : DifferentiableOn ℂ φ (Metric.ball 0 1))
    {B₁ B₂ B₃ : ℂ} (hB1_ne : B₁ ≠ 0)
    (h1 : Complex.taylorCoeffZero φ 1 = B₁)
    (h2 : Complex.taylorCoeffZero φ 2 = B₂)
    (h3 : Complex.taylorCoeffZero φ 3 = B₃) :
    ∃ u v : ℂ → ℂ, Complex.IsSchwarzMap u ∧ Complex.IsSchwarzMap v ∧
      Complex.taylorCoeffZero v 1 = -Complex.taylorCoeffZero u 1 ∧
      Complex.taylorCoeffZero f 2 =
        B₁ * Complex.taylorCoeffZero u 1 * τ / (1 + (lam : ℂ) + 2 * (δ : ℂ)) ∧
      Complex.taylorCoeffZero f 3 =
        B₁ ^ 2 * Complex.taylorCoeffZero u 1 ^ 2 * τ ^ 2 / (1 + (lam : ℂ) + 2 * (δ : ℂ)) ^ 2 +
          B₁ * τ * (Complex.taylorCoeffZero u 2 - Complex.taylorCoeffZero v 2) /
            (2 * (1 + 2 * (lam : ℂ) + 6 * (δ : ℂ))) ∧
      Complex.taylorCoeffZero f 4 =
        5 * B₁ ^ 2 * Complex.taylorCoeffZero u 1 * τ ^ 2 *
            (Complex.taylorCoeffZero u 2 - Complex.taylorCoeffZero v 2) /
            (4 * (1 + (lam : ℂ) + 2 * (δ : ℂ)) * (1 + 2 * (lam : ℂ) + 6 * (δ : ℂ))) +
          B₁ * τ * (Complex.taylorCoeffZero u 3 - Complex.taylorCoeffZero v 3) /
            (2 * (1 + 3 * (lam : ℂ) + 12 * (δ : ℂ))) +
          B₃ * Complex.taylorCoeffZero u 1 ^ 3 * τ / (1 + 3 * (lam : ℂ) + 12 * (δ : ℂ)) +
          B₂ * Complex.taylorCoeffZero u 1 * τ *
            (Complex.taylorCoeffZero u 2 + Complex.taylorCoeffZero v 2) /
            (1 + 3 * (lam : ℂ) + 12 * (δ : ℂ)) ∧
      Complex.taylorHankelDet f 2 2 =
        B₁ ^ 3 * Complex.taylorCoeffZero u 1 ^ 2 * τ ^ 3 *
            (Complex.taylorCoeffZero u 2 - Complex.taylorCoeffZero v 2) /
            (4 * (1 + (lam : ℂ) + 2 * (δ : ℂ)) ^ 2 * (1 + 2 * (lam : ℂ) + 6 * (δ : ℂ))) +
          B₁ ^ 2 * Complex.taylorCoeffZero u 1 * τ ^ 2 *
            (Complex.taylorCoeffZero u 3 - Complex.taylorCoeffZero v 3) /
            (2 * (1 + (lam : ℂ) + 2 * (δ : ℂ)) * (1 + 3 * (lam : ℂ) + 12 * (δ : ℂ))) +
          B₁ * B₂ * Complex.taylorCoeffZero u 1 ^ 2 * τ ^ 2 *
            (Complex.taylorCoeffZero u 2 + Complex.taylorCoeffZero v 2) /
            ((1 + (lam : ℂ) + 2 * (δ : ℂ)) * (1 + 3 * (lam : ℂ) + 12 * (δ : ℂ))) -
          B₁ ^ 2 * τ ^ 2 * (Complex.taylorCoeffZero u 2 - Complex.taylorCoeffZero v 2) ^ 2 /
            (4 * (1 + 2 * (lam : ℂ) + 6 * (δ : ℂ)) ^ 2) +
          (B₁ * B₃ * τ ^ 2 /
              ((1 + (lam : ℂ) + 2 * (δ : ℂ)) * (1 + 3 * (lam : ℂ) + 12 * (δ : ℂ))) -
            B₁ ^ 4 * τ ^ 4 / (1 + (lam : ℂ) + 2 * (δ : ℂ)) ^ 4) *
            Complex.taylorCoeffZero u 1 ^ 4 := by
  obtain ⟨hτ, hlam, hδ, _, hbi, hsub_f, hsub_g⟩ := isBiUnivalentSubord_iff.mp hf
  obtain ⟨u, hu, heq_u, _, hu1, hu2⟩ := hsub_f.exists_isSchwarzMap_taylorCoeffZero hφ_diff
  obtain ⟨v, hv, heq_v, _, hv1, hv2⟩ := hsub_g.exists_isSchwarzMap_taylorCoeffZero hφ_diff
  have hu3 : Complex.taylorCoeffZero (biSubordTransform τ lam δ f) 3 =
      Complex.taylorCoeffZero (φ ∘ u) 3 :=
    Complex.taylorCoeffZero_congr_ball heq_u 3
  have hv3 : Complex.taylorCoeffZero (biSubordTransform τ lam δ (Complex.biUnivalentInv f)) 3 =
      Complex.taylorCoeffZero (φ ∘ v) 3 :=
    Complex.taylorCoeffZero_congr_ball heq_v 3
  rw [taylorCoeffZero_comp_three hφ_diff hu] at hu3
  rw [taylorCoeffZero_comp_three hφ_diff hv] at hv3
  have hf_n := hbi.isNormalizedAnalytic
  have hg_n := hbi.isBiUnivalent_biUnivalentInv.isNormalizedAnalytic
  rw [taylorCoeffZero_biSubordTransform_one lam δ hf_n, h1] at hu1
  rw [taylorCoeffZero_biSubordTransform_two lam δ hf_n, h1, h2] at hu2
  rw [taylorCoeffZero_biSubordTransform_three lam δ hf_n, h1, h2, h3] at hu3
  rw [taylorCoeffZero_biSubordTransform_one lam δ hg_n,
    hbi.taylorCoeffZero_biUnivalentInv_two, h1] at hv1
  rw [taylorCoeffZero_biSubordTransform_two lam δ hg_n,
    hbi.taylorCoeffZero_biUnivalentInv_three, h1, h2] at hv2
  rw [taylorCoeffZero_biSubordTransform_three lam δ hg_n,
    hbi.taylorCoeffZero_biUnivalentInv_four, h1, h2, h3] at hv3
  obtain ⟨hd1, hd2, hd3⟩ := denom_pos hlam hδ
  let k₁ : ℂ := 1 + (lam : ℂ) + 2 * (δ : ℂ)
  let k₂ : ℂ := 1 + 2 * (lam : ℂ) + 6 * (δ : ℂ)
  let k₃ : ℂ := 1 + 3 * (lam : ℂ) + 12 * (δ : ℂ)
  have hk1 : k₁ ≠ 0 := by dsimp only [k₁]; exact_mod_cast hd1.ne'
  have hk2 : k₂ ≠ 0 := by dsimp only [k₂]; exact_mod_cast hd2.ne'
  have hk3 : k₃ ≠ 0 := by dsimp only [k₃]; exact_mod_cast hd3.ne'
  have hc1_d1 : Complex.taylorCoeffZero v 1 = -Complex.taylorCoeffZero u 1 := by
    have hsum : B₁ * (Complex.taylorCoeffZero u 1 + Complex.taylorCoeffZero v 1) = 0 := by
      have hu1' : (k₁ / τ) * Complex.taylorCoeffZero f 2 = B₁ * Complex.taylorCoeffZero u 1 := hu1
      have hv1' : (k₁ / τ) * (-Complex.taylorCoeffZero f 2) = B₁ * Complex.taylorCoeffZero v 1 :=
        hv1
      linear_combination -(hu1' + hv1')
    rcases mul_eq_zero.mp hsum with h0 | h0
    · exact absurd h0 hB1_ne
    · linear_combination h0
  have ha2 : Complex.taylorCoeffZero f 2 = B₁ * Complex.taylorCoeffZero u 1 * τ / k₁ := by
    calc Complex.taylorCoeffZero f 2
        = (τ / k₁) * ((k₁ / τ) * Complex.taylorCoeffZero f 2) := by field_simp [hk1, hτ]
      _ = (τ / k₁) * (B₁ * Complex.taylorCoeffZero u 1) := by rw [hu1]
      _ = B₁ * Complex.taylorCoeffZero u 1 * τ / k₁ := by ring
  have ha3 : Complex.taylorCoeffZero f 3 =
      B₁ ^ 2 * Complex.taylorCoeffZero u 1 ^ 2 * τ ^ 2 / k₁ ^ 2 +
        B₁ * τ * (Complex.taylorCoeffZero u 2 - Complex.taylorCoeffZero v 2) / (2 * k₂) := by
    have hdiff :
        (k₂ / τ) * (2 * Complex.taylorCoeffZero f 3 - 2 * Complex.taylorCoeffZero f 2 ^ 2) =
          B₁ * (Complex.taylorCoeffZero u 2 - Complex.taylorCoeffZero v 2) := by
      have hu2' : (k₂ / τ) * Complex.taylorCoeffZero f 3 =
          B₁ * Complex.taylorCoeffZero u 2 + B₂ * Complex.taylorCoeffZero u 1 ^ 2 := hu2
      have hv2' : (k₂ / τ) * (2 * Complex.taylorCoeffZero f 2 ^ 2 - Complex.taylorCoeffZero f 3) =
          B₁ * Complex.taylorCoeffZero v 2 + B₂ * Complex.taylorCoeffZero v 1 ^ 2 := hv2
      rw [hc1_d1, neg_sq] at hv2'
      linear_combination hu2' - hv2'
    calc Complex.taylorCoeffZero f 3
        = Complex.taylorCoeffZero f 2 ^ 2 + (τ / (2 * k₂)) *
            ((k₂ / τ) *
              (2 * Complex.taylorCoeffZero f 3 - 2 * Complex.taylorCoeffZero f 2 ^ 2)) := by
          field_simp [hk2, hτ]
          ring
      _ = (B₁ * Complex.taylorCoeffZero u 1 * τ / k₁) ^ 2 +
            (τ / (2 * k₂)) *
              (B₁ * (Complex.taylorCoeffZero u 2 - Complex.taylorCoeffZero v 2)) := by
          rw [hdiff, ha2]
      _ = B₁ ^ 2 * Complex.taylorCoeffZero u 1 ^ 2 * τ ^ 2 / k₁ ^ 2 +
            B₁ * τ * (Complex.taylorCoeffZero u 2 - Complex.taylorCoeffZero v 2) / (2 * k₂) := by
          field_simp [hk1, hk2]
  have ha4 : Complex.taylorCoeffZero f 4 =
      5 * B₁ ^ 2 * Complex.taylorCoeffZero u 1 * τ ^ 2 *
          (Complex.taylorCoeffZero u 2 - Complex.taylorCoeffZero v 2) / (4 * k₁ * k₂) +
        B₁ * τ * (Complex.taylorCoeffZero u 3 - Complex.taylorCoeffZero v 3) / (2 * k₃) +
        B₃ * Complex.taylorCoeffZero u 1 ^ 3 * τ / k₃ +
        B₂ * Complex.taylorCoeffZero u 1 * τ *
          (Complex.taylorCoeffZero u 2 + Complex.taylorCoeffZero v 2) / k₃ := by
    have hdiff : (k₃ / τ) * (2 * Complex.taylorCoeffZero f 4 + 5 * Complex.taylorCoeffZero f 2 ^ 3 -
          5 * Complex.taylorCoeffZero f 2 * Complex.taylorCoeffZero f 3) =
        B₁ * (Complex.taylorCoeffZero u 3 - Complex.taylorCoeffZero v 3) +
          2 * B₂ * Complex.taylorCoeffZero u 1 *
            (Complex.taylorCoeffZero u 2 + Complex.taylorCoeffZero v 2) +
          2 * B₃ * Complex.taylorCoeffZero u 1 ^ 3 := by
      have hu3' : (k₃ / τ) * Complex.taylorCoeffZero f 4 =
          B₁ * Complex.taylorCoeffZero u 3 +
            2 * B₂ * Complex.taylorCoeffZero u 1 * Complex.taylorCoeffZero u 2 +
            B₃ * Complex.taylorCoeffZero u 1 ^ 3 := hu3
      have hv3' : (k₃ / τ) * (-(5 * Complex.taylorCoeffZero f 2 ^ 3 -
            5 * Complex.taylorCoeffZero f 2 * Complex.taylorCoeffZero f 3 +
            Complex.taylorCoeffZero f 4)) =
          B₁ * Complex.taylorCoeffZero v 3 +
            2 * B₂ * Complex.taylorCoeffZero v 1 * Complex.taylorCoeffZero v 2 +
            B₃ * Complex.taylorCoeffZero v 1 ^ 3 := hv3
      rw [hc1_d1] at hv3'
      linear_combination hu3' - hv3'
    calc Complex.taylorCoeffZero f 4
        = (τ / (2 * k₃)) * ((k₃ / τ) * (2 * Complex.taylorCoeffZero f 4 +
            5 * Complex.taylorCoeffZero f 2 ^ 3 -
            5 * Complex.taylorCoeffZero f 2 * Complex.taylorCoeffZero f 3)) -
          (5 / 2 : ℂ) * (Complex.taylorCoeffZero f 2 ^ 3 -
            Complex.taylorCoeffZero f 2 * Complex.taylorCoeffZero f 3) := by
          field_simp [hk3, hτ]
          ring
      _ = (τ / (2 * k₃)) * (B₁ * (Complex.taylorCoeffZero u 3 - Complex.taylorCoeffZero v 3) +
            2 * B₂ * Complex.taylorCoeffZero u 1 *
              (Complex.taylorCoeffZero u 2 + Complex.taylorCoeffZero v 2) +
            2 * B₃ * Complex.taylorCoeffZero u 1 ^ 3) -
          (5 / 2 : ℂ) * ((B₁ * Complex.taylorCoeffZero u 1 * τ / k₁) ^ 3 -
            (B₁ * Complex.taylorCoeffZero u 1 * τ / k₁) *
              (B₁ ^ 2 * Complex.taylorCoeffZero u 1 ^ 2 * τ ^ 2 / k₁ ^ 2 +
                B₁ * τ * (Complex.taylorCoeffZero u 2 - Complex.taylorCoeffZero v 2) /
                  (2 * k₂))) := by
          rw [hdiff, ha2, ha3]
      _ = 5 * B₁ ^ 2 * Complex.taylorCoeffZero u 1 * τ ^ 2 *
            (Complex.taylorCoeffZero u 2 - Complex.taylorCoeffZero v 2) / (4 * k₁ * k₂) +
          B₁ * τ * (Complex.taylorCoeffZero u 3 - Complex.taylorCoeffZero v 3) / (2 * k₃) +
          B₃ * Complex.taylorCoeffZero u 1 ^ 3 * τ / k₃ +
          B₂ * Complex.taylorCoeffZero u 1 * τ *
            (Complex.taylorCoeffZero u 2 + Complex.taylorCoeffZero v 2) / k₃ := by
          field_simp [hk1, hk2, hk3]
          ring
  have hdet : Complex.taylorHankelDet f 2 2 =
      B₁ ^ 3 * Complex.taylorCoeffZero u 1 ^ 2 * τ ^ 3 *
          (Complex.taylorCoeffZero u 2 - Complex.taylorCoeffZero v 2) / (4 * k₁ ^ 2 * k₂) +
        B₁ ^ 2 * Complex.taylorCoeffZero u 1 * τ ^ 2 *
          (Complex.taylorCoeffZero u 3 - Complex.taylorCoeffZero v 3) / (2 * k₁ * k₃) +
        B₁ * B₂ * Complex.taylorCoeffZero u 1 ^ 2 * τ ^ 2 *
          (Complex.taylorCoeffZero u 2 + Complex.taylorCoeffZero v 2) / (k₁ * k₃) -
        B₁ ^ 2 * τ ^ 2 * (Complex.taylorCoeffZero u 2 - Complex.taylorCoeffZero v 2) ^ 2 /
          (4 * k₂ ^ 2) +
        (B₁ * B₃ * τ ^ 2 / (k₁ * k₃) - B₁ ^ 4 * τ ^ 4 / k₁ ^ 4) *
          Complex.taylorCoeffZero u 1 ^ 4 := by
    rw [Complex.taylorHankelDet_def, Complex.coeffHankelDet_two, ha2, ha3, ha4]
    field_simp [hk1, hk2, hk3]
    ring
  exact ⟨u, v, hu, hv, hc1_d1, ha2, ha3, ha4, hdet⟩

/-- Tighter Schur-parameter bound on `‖Complex.taylorHankelDet f 2 2‖` for any
`f ∈ IsBiUnivalentSubord τ lam δ φ`. -/
theorem norm_hankelTwoTwo_le_schur {τ : ℂ} {lam δ : ℝ} {φ f : ℂ → ℂ}
    (hf : IsBiUnivalentSubord τ lam δ φ f)
    (hφ_diff : DifferentiableOn ℂ φ (Metric.ball 0 1))
    {B₁ B₂ B₃ : ℝ} (hB1 : 0 < B₁)
    (h1 : Complex.taylorCoeffZero φ 1 = (B₁ : ℂ))
    (h2 : Complex.taylorCoeffZero φ 2 = (B₂ : ℂ))
    (h3 : Complex.taylorCoeffZero φ 3 = (B₃ : ℂ)) :
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧
      ‖Complex.taylorHankelDet f 2 2‖ ≤ schurHankelBound τ lam δ B₁ B₂ B₃ c := by
  have hB1_ne : (B₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hB1.ne'
  obtain ⟨u, v, hu, hv, hd1_eq, _, _, _, hdet⟩ :=
    subord_coeff_relations hf hφ_diff hB1_ne h1 h2 h3
  obtain ⟨_, hlam, hδ, _, _⟩ := isBiUnivalentSubord_iff.mp hf
  obtain ⟨hd1, hd2, hd3⟩ := denom_pos hlam hδ
  obtain ⟨x, ξ, hx, hξ, hu2, hu3⟩ := lemma_1_repaired hu
  obtain ⟨y, η, hy, hη, hv2, hv3⟩ := lemma_1_repaired hv
  set c₁ := Complex.taylorCoeffZero u 1
  let c : ℝ := ‖c₁‖
  have hc0 : 0 ≤ c := norm_nonneg c₁
  have hc1 : c ≤ 1 := hu.norm_taylorCoeffZero_le_one 1
  have hd1_norm : ‖Complex.taylorCoeffZero v 1‖ = c := by
    rw [hd1_eq, norm_neg]
  have hS_norm : ‖(1 - ((c ^ 2 : ℝ) : ℂ))‖ = 1 - c ^ 2 := by
    have hnn : 0 ≤ 1 - c ^ 2 := by nlinarith
    rw [show (1 - ((c ^ 2 : ℝ) : ℂ)) = ((1 - c ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg hnn]
  have hc2_sub : ‖Complex.taylorCoeffZero u 2 - Complex.taylorCoeffZero v 2‖ ≤ 2 * (1 - c ^ 2) := by
    rw [hu2, hv2, hd1_norm]
    have hxy : ‖x - y‖ ≤ 2 := (norm_sub_le x y).trans (by linarith)
    calc ‖(1 - ((c ^ 2 : ℝ) : ℂ)) * x - (1 - ((c ^ 2 : ℝ) : ℂ)) * y‖
        = ‖1 - ((c ^ 2 : ℝ) : ℂ)‖ * ‖x - y‖ := by
          rw [← mul_sub, norm_mul]
      _ = (1 - c ^ 2) * ‖x - y‖ := by rw [hS_norm]
      _ ≤ (1 - c ^ 2) * 2 := by gcongr; nlinarith
      _ = 2 * (1 - c ^ 2) := by ring
  have hc2_add : ‖Complex.taylorCoeffZero u 2 + Complex.taylorCoeffZero v 2‖ ≤ 2 * (1 - c ^ 2) := by
    rw [hu2, hv2, hd1_norm]
    have hxy : ‖x + y‖ ≤ 2 := (norm_add_le x y).trans (by linarith)
    calc ‖(1 - ((c ^ 2 : ℝ) : ℂ)) * x + (1 - ((c ^ 2 : ℝ) : ℂ)) * y‖
        = ‖1 - ((c ^ 2 : ℝ) : ℂ)‖ * ‖x + y‖ := by
          rw [← mul_add, norm_mul]
      _ = (1 - c ^ 2) * ‖x + y‖ := by rw [hS_norm]
      _ ≤ (1 - c ^ 2) * 2 := by gcongr; nlinarith
      _ = 2 * (1 - c ^ 2) := by ring
  have hc3_sub : ‖Complex.taylorCoeffZero u 3 - Complex.taylorCoeffZero v 3‖ ≤ 2 * (1 - c ^ 2) := by
    rw [hu3, hv3, hd1_norm, hd1_eq, map_neg]
    have hfac :
        ((1 - ((c ^ 2 : ℝ) : ℂ)) * (1 - ((‖x‖ ^ 2 : ℝ) : ℂ)) * ξ -
            starRingEnd ℂ c₁ * (1 - ((c ^ 2 : ℝ) : ℂ)) * x ^ 2) -
          ((1 - ((c ^ 2 : ℝ) : ℂ)) * (1 - ((‖y‖ ^ 2 : ℝ) : ℂ)) * η -
            (-starRingEnd ℂ c₁) * (1 - ((c ^ 2 : ℝ) : ℂ)) * y ^ 2) =
          (1 - ((c ^ 2 : ℝ) : ℂ)) *
            (((1 - ((‖x‖ ^ 2 : ℝ) : ℂ)) * ξ - (1 - ((‖y‖ ^ 2 : ℝ) : ℂ)) * η) -
              starRingEnd ℂ c₁ * (x ^ 2 + y ^ 2)) := by ring
    rw [hfac, norm_mul, hS_norm]
    have hx1 : 0 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    have hy1 : 0 ≤ 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
    have hnx : ‖(1 - ((‖x‖ ^ 2 : ℝ) : ℂ)) * ξ‖ ≤ 1 - ‖x‖ ^ 2 := by
      rw [norm_mul, show (1 - ((‖x‖ ^ 2 : ℝ) : ℂ)) = ((1 - ‖x‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg hx1]
      exact mul_le_of_le_one_right hx1 hξ
    have hny : ‖(1 - ((‖y‖ ^ 2 : ℝ) : ℂ)) * η‖ ≤ 1 - ‖y‖ ^ 2 := by
      rw [norm_mul, show (1 - ((‖y‖ ^ 2 : ℝ) : ℂ)) = ((1 - ‖y‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg hy1]
      exact mul_le_of_le_one_right hy1 hη
    have hnxy : ‖starRingEnd ℂ c₁ * (x ^ 2 + y ^ 2)‖ ≤ c * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
      rw [norm_mul, Complex.norm_conj]
      refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) hc0
      rw [norm_pow, norm_pow]
    have hbr : ‖((1 - ((‖x‖ ^ 2 : ℝ) : ℂ)) * ξ - (1 - ((‖y‖ ^ 2 : ℝ) : ℂ)) * η) -
        starRingEnd ℂ c₁ * (x ^ 2 + y ^ 2)‖ ≤ 2 := by
      have h1_le : (1 - ‖x‖ ^ 2) + (1 - ‖y‖ ^ 2) + c * (‖x‖ ^ 2 + ‖y‖ ^ 2) =
          2 + (c - 1) * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by ring
      have hnonpos : (c - 1) * (‖x‖ ^ 2 + ‖y‖ ^ 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      calc ‖((1 - ((‖x‖ ^ 2 : ℝ) : ℂ)) * ξ - (1 - ((‖y‖ ^ 2 : ℝ) : ℂ)) * η) -
              starRingEnd ℂ c₁ * (x ^ 2 + y ^ 2)‖
          ≤ ‖(1 - ((‖x‖ ^ 2 : ℝ) : ℂ)) * ξ - (1 - ((‖y‖ ^ 2 : ℝ) : ℂ)) * η‖ +
              ‖starRingEnd ℂ c₁ * (x ^ 2 + y ^ 2)‖ := norm_sub_le _ _
        _ ≤ (‖(1 - ((‖x‖ ^ 2 : ℝ) : ℂ)) * ξ‖ + ‖(1 - ((‖y‖ ^ 2 : ℝ) : ℂ)) * η‖) +
              c * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
            gcongr
            exact norm_sub_le _ _
        _ ≤ (1 - ‖x‖ ^ 2) + (1 - ‖y‖ ^ 2) + c * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by linarith
        _ ≤ 2 := by linarith
    calc (1 - c ^ 2) * _ ≤ (1 - c ^ 2) * 2 := by gcongr; nlinarith
      _ = 2 * (1 - c ^ 2) := by ring
  let k₁ : ℝ := 1 + lam + 2 * δ
  let k₂ : ℝ := 1 + 2 * lam + 6 * δ
  let k₃ : ℝ := 1 + 3 * lam + 12 * δ
  have hk1_pos : 0 < k₁ := hd1
  have hk2_pos : 0 < k₂ := hd2
  have hk3_pos : 0 < k₃ := hd3
  have hk1_c : 1 + (lam : ℂ) + 2 * (δ : ℂ) = (k₁ : ℂ) := by
    dsimp only [k₁]; push_cast; ring
  have hk2_c : 1 + 2 * (lam : ℂ) + 6 * (δ : ℂ) = (k₂ : ℂ) := by
    dsimp only [k₂]; push_cast; ring
  have hk3_c : 1 + 3 * (lam : ℂ) + 12 * (δ : ℂ) = (k₃ : ℂ) := by
    dsimp only [k₃]; push_cast; ring
  rw [hk1_c, hk2_c, hk3_c] at hdet
  have ht1 : ‖(B₁ : ℂ) ^ 3 * c₁ ^ 2 * τ ^ 3 *
      (Complex.taylorCoeffZero u 2 - Complex.taylorCoeffZero v 2) /
      (4 * (k₁ : ℂ) ^ 2 * (k₂ : ℂ))‖ ≤
      B₁ * ‖τ‖ ^ 2 * (c ^ 2 * (1 - c ^ 2) * (B₁ ^ 2 * ‖τ‖ / (2 * k₁ ^ 2 * k₂))) := by
    rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
      norm_pow, norm_pow, norm_pow, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hB1.le,
      Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg hk1_pos.le,
      Complex.norm_real, Real.norm_of_nonneg hk2_pos.le]
    have hnum := mul_le_mul_of_nonneg_left hc2_sub (by positivity : 0 ≤ B₁ ^ 3 * c ^ 2 * ‖τ‖ ^ 3)
    have hdiv := div_le_div_of_nonneg_right hnum (by positivity : 0 ≤ 4 * k₁ ^ 2 * k₂)
    exact hdiv.trans_eq (by field_simp; ring)
  have ht2 : ‖(B₁ : ℂ) ^ 2 * c₁ * τ ^ 2 *
      (Complex.taylorCoeffZero u 3 - Complex.taylorCoeffZero v 3) /
      (2 * (k₁ : ℂ) * (k₃ : ℂ))‖ ≤
      B₁ * ‖τ‖ ^ 2 * (B₁ * c * (1 - c ^ 2) / (k₁ * k₃)) := by
    rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
      norm_pow, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hB1.le,
      Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg hk1_pos.le,
      Complex.norm_real, Real.norm_of_nonneg hk3_pos.le]
    have hnum := mul_le_mul_of_nonneg_left hc3_sub (by positivity : 0 ≤ B₁ ^ 2 * c * ‖τ‖ ^ 2)
    have hdiv := div_le_div_of_nonneg_right hnum (by positivity : 0 ≤ 2 * k₁ * k₃)
    exact hdiv.trans_eq (by field_simp)
  have ht3 : ‖(B₁ : ℂ) * (B₂ : ℂ) * c₁ ^ 2 * τ ^ 2 *
      (Complex.taylorCoeffZero u 2 + Complex.taylorCoeffZero v 2) /
      ((k₁ : ℂ) * (k₃ : ℂ))‖ ≤
      B₁ * ‖τ‖ ^ 2 * (c ^ 2 * (1 - c ^ 2) * (2 * |B₂| / (k₁ * k₃))) := by
    rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
      norm_pow, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hB1.le,
      Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_real, Real.norm_of_nonneg hk1_pos.le,
      Complex.norm_real, Real.norm_of_nonneg hk3_pos.le]
    have hnum := mul_le_mul_of_nonneg_left hc2_add (by positivity : 0 ≤ B₁ * |B₂| * c ^ 2 * ‖τ‖ ^ 2)
    have hdiv := div_le_div_of_nonneg_right hnum (by positivity : 0 ≤ k₁ * k₃)
    exact hdiv.trans_eq (by ring)
  have ht4 : ‖(B₁ : ℂ) ^ 2 * τ ^ 2 *
      (Complex.taylorCoeffZero u 2 - Complex.taylorCoeffZero v 2) ^ 2 /
      (4 * (k₂ : ℂ) ^ 2)‖ ≤
      B₁ * ‖τ‖ ^ 2 * (B₁ * (1 - c ^ 2) ^ 2 / k₂ ^ 2) := by
    rw [norm_div, norm_mul, norm_mul, norm_mul,
      norm_pow, norm_pow, norm_pow, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hB1.le,
      Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg hk2_pos.le]
    have hsq : ‖Complex.taylorCoeffZero u 2 - Complex.taylorCoeffZero v 2‖ ^ 2 ≤
        (2 * (1 - c ^ 2)) ^ 2 := by
      gcongr
    have hnum := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ B₁ ^ 2 * ‖τ‖ ^ 2)
    have hdiv := div_le_div_of_nonneg_right hnum (by positivity : 0 ≤ 4 * k₂ ^ 2)
    exact hdiv.trans_eq (by field_simp; ring)
  have ht5 : ‖((B₁ : ℂ) * (B₃ : ℂ) * τ ^ 2 / ((k₁ : ℂ) * (k₃ : ℂ)) -
      (B₁ : ℂ) ^ 4 * τ ^ 4 / (k₁ : ℂ) ^ 4) * c₁ ^ 4‖ =
      B₁ * ‖τ‖ ^ 2 * (‖(B₃ : ℂ) / ((k₁ * k₃ : ℝ) : ℂ) -
        (B₁ : ℂ) ^ 3 * τ ^ 2 / ((k₁ ^ 4 : ℝ) : ℂ)‖ * c ^ 4) := by
    have hfac : ((B₁ : ℂ) * (B₃ : ℂ) * τ ^ 2 / ((k₁ : ℂ) * (k₃ : ℂ)) -
        (B₁ : ℂ) ^ 4 * τ ^ 4 / (k₁ : ℂ) ^ 4) * c₁ ^ 4 =
        (B₁ : ℂ) * τ ^ 2 *
          ((B₃ : ℂ) / ((k₁ * k₃ : ℝ) : ℂ) - (B₁ : ℂ) ^ 3 * τ ^ 2 / ((k₁ ^ 4 : ℝ) : ℂ)) *
          c₁ ^ 4 := by
      push_cast
      ring
    rw [hfac, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hB1.le]
    ring
  have hdet' : ‖Complex.taylorHankelDet f 2 2‖ ≤
      ‖(B₁ : ℂ) ^ 3 * c₁ ^ 2 * τ ^ 3 *
          (Complex.taylorCoeffZero u 2 - Complex.taylorCoeffZero v 2) /
          (4 * (k₁ : ℂ) ^ 2 * (k₂ : ℂ))‖ +
        ‖(B₁ : ℂ) ^ 2 * c₁ * τ ^ 2 *
          (Complex.taylorCoeffZero u 3 - Complex.taylorCoeffZero v 3) /
          (2 * (k₁ : ℂ) * (k₃ : ℂ))‖ +
        ‖(B₁ : ℂ) * (B₂ : ℂ) * c₁ ^ 2 * τ ^ 2 *
          (Complex.taylorCoeffZero u 2 + Complex.taylorCoeffZero v 2) /
          ((k₁ : ℂ) * (k₃ : ℂ))‖ +
        ‖(B₁ : ℂ) ^ 2 * τ ^ 2 *
          (Complex.taylorCoeffZero u 2 - Complex.taylorCoeffZero v 2) ^ 2 /
          (4 * (k₂ : ℂ) ^ 2)‖ +
        ‖((B₁ : ℂ) * (B₃ : ℂ) * τ ^ 2 / ((k₁ : ℂ) * (k₃ : ℂ)) -
          (B₁ : ℂ) ^ 4 * τ ^ 4 / (k₁ : ℂ) ^ 4) * c₁ ^ 4‖ := by
    rw [hdet]
    refine (norm_add_le _ _).trans ?_
    refine add_le_add ?_ le_rfl
    refine (norm_sub_le _ _).trans ?_
    refine add_le_add ?_ le_rfl
    refine (norm_add_le _ _).trans ?_
    exact add_le_add (norm_add_le _ _) le_rfl
  refine ⟨c, hc0, hc1, ?_⟩
  rw [schurHankelBound_def]
  have hsum : ‖Complex.taylorHankelDet f 2 2‖ ≤
      B₁ * ‖τ‖ ^ 2 * (c ^ 2 * (1 - c ^ 2) * (B₁ ^ 2 * ‖τ‖ / (2 * k₁ ^ 2 * k₂))) +
        B₁ * ‖τ‖ ^ 2 * (B₁ * c * (1 - c ^ 2) / (k₁ * k₃)) +
        B₁ * ‖τ‖ ^ 2 * (c ^ 2 * (1 - c ^ 2) * (2 * |B₂| / (k₁ * k₃))) +
        B₁ * ‖τ‖ ^ 2 * (B₁ * (1 - c ^ 2) ^ 2 / k₂ ^ 2) +
        B₁ * ‖τ‖ ^ 2 * (‖(B₃ : ℂ) / ((k₁ * k₃ : ℝ) : ℂ) -
          (B₁ : ℂ) ^ 3 * τ ^ 2 / ((k₁ ^ 4 : ℝ) : ℂ)‖ * c ^ 4) := by
    linarith [hdet', ht1, ht2, ht3, ht4, ht5]
  exact hsum.trans_eq (by dsimp only [k₁, k₂, k₃]; ring)

/-! ### Theorem 2.1 (`main.tex:230-243`) -/

/-- Comparison lemma: for `c ∈ [0, 1]`, `1 ≤ lam`, `0 ≤ δ`, `0 < B₁`, `schurHankelBound` is
bounded above by the Theorem 2.1 upper bound `B₁ |τ|² (P + Q + R)`. -/
theorem schurHankelBound_le_theorem_1 {τ : ℂ} {lam δ B₁ B₂ B₃ c : ℝ}
    (hlam : 1 ≤ lam) (hδ : 0 ≤ δ) (hB1 : 0 < B₁) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    schurHankelBound τ lam δ B₁ B₂ B₃ c ≤
      B₁ * ‖τ‖ ^ 2 * (hankelP τ lam δ B₁ B₂ B₃ + hankelQ τ lam δ B₁ B₂ + hankelR lam δ B₁) := by
  obtain ⟨hd1, hd2, hd3⟩ := denom_pos hlam hδ
  have hs0 : 0 ≤ 1 - c ^ 2 := by nlinarith
  have hc4_le : c ^ 4 ≤ 1 := pow_le_one₀ hc0 hc1
  have hc1s_le : c * (1 - c ^ 2) ≤ 2 := by
    have h1 : c * (1 - c ^ 2) ≤ 1 * 1 := mul_le_mul hc1 (by nlinarith) hs0 zero_le_one
    linarith
  have hc2s_le : c ^ 2 * (1 - c ^ 2) ≤ 1 :=
    (mul_le_mul (pow_le_one₀ hc0 hc1) (by nlinarith) hs0 zero_le_one).trans_eq (mul_one 1)
  have hs2_le : (1 - c ^ 2) ^ 2 ≤ 4 := by
    have h1 : (1 - c ^ 2) ^ 2 ≤ 1 := pow_le_one₀ hs0 (by nlinarith)
    linarith
  have h1 : ‖(B₃ : ℂ) / (((1 + lam + 2 * δ) * (1 + 3 * lam + 12 * δ) : ℝ) : ℂ) -
        (B₁ : ℂ) ^ 3 * τ ^ 2 / (((1 + lam + 2 * δ) ^ 4 : ℝ) : ℂ)‖ * c ^ 4 ≤
      ‖(B₃ : ℂ) / (((1 + lam + 2 * δ) * (1 + 3 * lam + 12 * δ) : ℝ) : ℂ) -
        (B₁ : ℂ) ^ 3 * τ ^ 2 / (((1 + lam + 2 * δ) ^ 4 : ℝ) : ℂ)‖ :=
    mul_le_of_le_one_right (norm_nonneg _) hc4_le
  have h2 : B₁ * c * (1 - c ^ 2) / ((1 + lam + 2 * δ) * (1 + 3 * lam + 12 * δ)) ≤
      2 * B₁ / ((1 + lam + 2 * δ) * (1 + 3 * lam + 12 * δ)) := by
    rw [show B₁ * c * (1 - c ^ 2) = B₁ * (c * (1 - c ^ 2)) by ring]
    exact div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hc1s_le hB1.le).trans_eq (mul_comm B₁ 2)) (by positivity)
  have h3a : c ^ 2 * (1 - c ^ 2) *
      (B₁ ^ 2 * ‖τ‖ / (2 * (1 + lam + 2 * δ) ^ 2 * (1 + 2 * lam + 6 * δ))) ≤
      B₁ ^ 2 * ‖τ‖ / ((1 + lam + 2 * δ) ^ 2 * (1 + 2 * lam + 6 * δ)) := by
    have hb : B₁ ^ 2 * ‖τ‖ / (2 * (1 + lam + 2 * δ) ^ 2 * (1 + 2 * lam + 6 * δ)) ≤
        B₁ ^ 2 * ‖τ‖ / ((1 + lam + 2 * δ) ^ 2 * (1 + 2 * lam + 6 * δ)) := by
      gcongr
      nlinarith
    exact (mul_le_of_le_one_left (by positivity) hc2s_le).trans hb
  have h3b : c ^ 2 * (1 - c ^ 2) * (2 * |B₂| / ((1 + lam + 2 * δ) * (1 + 3 * lam + 12 * δ))) ≤
      4 * |B₂| / ((1 + lam + 2 * δ) * (1 + 3 * lam + 12 * δ)) := by
    have hb : 2 * |B₂| / ((1 + lam + 2 * δ) * (1 + 3 * lam + 12 * δ)) ≤
        4 * |B₂| / ((1 + lam + 2 * δ) * (1 + 3 * lam + 12 * δ)) := by
      gcongr
      linarith [abs_nonneg B₂]
    exact (mul_le_of_le_one_left (by positivity) hc2s_le).trans hb
  have h4 : B₁ * (1 - c ^ 2) ^ 2 / (1 + 2 * lam + 6 * δ) ^ 2 ≤
      4 * B₁ / (1 + 2 * lam + 6 * δ) ^ 2 := by
    exact div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hs2_le hB1.le).trans_eq (mul_comm B₁ 4)) (by positivity)
  rw [schurHankelBound_def, hankelP_def, hankelQ_def, hankelR_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hcomb :
      (‖(B₃ : ℂ) / (((1 + lam + 2 * δ) * (1 + 3 * lam + 12 * δ) : ℝ) : ℂ) -
            (B₁ : ℂ) ^ 3 * τ ^ 2 / (((1 + lam + 2 * δ) ^ 4 : ℝ) : ℂ)‖ +
          B₁ / (1 + 2 * lam + 6 * δ) ^ 2 +
          B₁ ^ 2 * ‖τ‖ / (2 * (1 + lam + 2 * δ) ^ 2 * (1 + 2 * lam + 6 * δ)) +
          (B₁ + 2 * |B₂|) / ((1 + lam + 2 * δ) * (1 + 3 * lam + 12 * δ))) +
        ((B₁ + 2 * |B₂|) / ((1 + lam + 2 * δ) * (1 + 3 * lam + 12 * δ)) +
          2 * B₁ / (1 + 2 * lam + 6 * δ) ^ 2 +
          B₁ ^ 2 * ‖τ‖ / (2 * (1 + lam + 2 * δ) ^ 2 * (1 + 2 * lam + 6 * δ))) +
        B₁ / (1 + 2 * lam + 6 * δ) ^ 2 =
      ‖(B₃ : ℂ) / (((1 + lam + 2 * δ) * (1 + 3 * lam + 12 * δ) : ℝ) : ℂ) -
            (B₁ : ℂ) ^ 3 * τ ^ 2 / (((1 + lam + 2 * δ) ^ 4 : ℝ) : ℂ)‖ +
        2 * B₁ / ((1 + lam + 2 * δ) * (1 + 3 * lam + 12 * δ)) +
        B₁ ^ 2 * ‖τ‖ / ((1 + lam + 2 * δ) ^ 2 * (1 + 2 * lam + 6 * δ)) +
        4 * |B₂| / ((1 + lam + 2 * δ) * (1 + 3 * lam + 12 * δ)) +
        4 * B₁ / (1 + 2 * lam + 6 * δ) ^ 2 := by
    field_simp
    ring
  rw [hcomb]
  have hsplit : c ^ 2 * (1 - c ^ 2) *
      (B₁ ^ 2 * ‖τ‖ / (2 * (1 + lam + 2 * δ) ^ 2 * (1 + 2 * lam + 6 * δ)) +
        2 * |B₂| / ((1 + lam + 2 * δ) * (1 + 3 * lam + 12 * δ))) =
      c ^ 2 * (1 - c ^ 2) *
          (B₁ ^ 2 * ‖τ‖ / (2 * (1 + lam + 2 * δ) ^ 2 * (1 + 2 * lam + 6 * δ))) +
        c ^ 2 * (1 - c ^ 2) * (2 * |B₂| / ((1 + lam + 2 * δ) * (1 + 3 * lam + 12 * δ))) := by
    ring
  rw [hsplit]
  linarith [h1, h2, h3a, h3b, h4]

/-- Theorem 2.1 (`main.tex:230-243`) for any holomorphic target symbol `φ` on
`Metric.ball 0 1` with real Taylor coefficients `B₁ > 0`, `B₂`, `B₃`. -/
theorem theorem_1_of_differentiableOn {τ : ℂ} {lam δ : ℝ} {φ f : ℂ → ℂ}
    (hf : IsBiUnivalentSubord τ lam δ φ f)
    (hφ_diff : DifferentiableOn ℂ φ (Metric.ball 0 1))
    {B₁ B₂ B₃ : ℝ} (hB1 : 0 < B₁)
    (h1 : Complex.taylorCoeffZero φ 1 = (B₁ : ℂ))
    (h2 : Complex.taylorCoeffZero φ 2 = (B₂ : ℂ))
    (h3 : Complex.taylorCoeffZero φ 3 = (B₃ : ℂ)) :
    ‖Complex.taylorHankelDet f 2 2‖ ≤
      B₁ * ‖τ‖ ^ 2 * (hankelP τ lam δ B₁ B₂ B₃ + hankelQ τ lam δ B₁ B₂ + hankelR lam δ B₁) := by
  obtain ⟨_, hlam, hδ, _⟩ := isBiUnivalentSubord_iff.mp hf
  obtain ⟨c, hc0, hc1, hle⟩ := norm_hankelTwoTwo_le_schur hf hφ_diff hB1 h1 h2 h3
  exact hle.trans (schurHankelBound_le_theorem_1 hlam hδ hB1 hc0 hc1)

/-- Theorem 2.1 (`main.tex:230-243`) under the standing target-symbol class
`IsSymmetricCaratheodorySymbol φ` with explicit real coefficients `B₁, B₂, B₃`. -/
theorem theorem_1_eq {τ : ℂ} {lam δ : ℝ} {φ f : ℂ → ℂ}
    (hφ : IsSymmetricCaratheodorySymbol φ)
    (hf : IsBiUnivalentSubord τ lam δ φ f)
    {B₁ B₂ B₃ : ℝ}
    (h1 : Complex.taylorCoeffZero φ 1 = (B₁ : ℂ))
    (h2 : Complex.taylorCoeffZero φ 2 = (B₂ : ℂ))
    (h3 : Complex.taylorCoeffZero φ 3 = (B₃ : ℂ)) :
    ‖Complex.taylorHankelDet f 2 2‖ ≤
      B₁ * ‖τ‖ ^ 2 * (hankelP τ lam δ B₁ B₂ B₃ + hankelQ τ lam δ B₁ B₂ + hankelR lam δ B₁) := by
  have hB1_pos : 0 < B₁ := by
    have hre := congrArg Complex.re h1
    rw [Complex.taylorCoeffZero_one, Complex.ofReal_re] at hre
    linarith [hφ.deriv_zero_eq_re.2]
  exact theorem_1_of_differentiableOn hf hφ.differentiableOn hB1_pos h1 h2 h3

/-- Theorem 2.1 (`main.tex:230-243`): for `f ∈ IsBiUnivalentSubord τ lam δ φ` and any
standing target symbol `φ ∈ IsSymmetricCaratheodorySymbol`,
`|a₂ a₄ - a₃²| ≤ B₁ |τ|² (P + Q + R)` where `Bₖ = (Complex.taylorCoeffZero φ k).re`. -/
theorem theorem_1 {τ : ℂ} {lam δ : ℝ} {φ f : ℂ → ℂ}
    (hφ : IsSymmetricCaratheodorySymbol φ)
    (hf : IsBiUnivalentSubord τ lam δ φ f) :
    ‖Complex.taylorHankelDet f 2 2‖ ≤
      (Complex.taylorCoeffZero φ 1).re * ‖τ‖ ^ 2 *
        (hankelP τ lam δ (Complex.taylorCoeffZero φ 1).re
            (Complex.taylorCoeffZero φ 2).re (Complex.taylorCoeffZero φ 3).re +
          hankelQ τ lam δ (Complex.taylorCoeffZero φ 1).re
            (Complex.taylorCoeffZero φ 2).re +
          hankelR lam δ (Complex.taylorCoeffZero φ 1).re) := by
  have h1 : Complex.taylorCoeffZero φ 1 = ((Complex.taylorCoeffZero φ 1).re : ℂ) :=
    Complex.ext rfl (hφ.taylorCoeffZero_im_eq_zero 1)
  have h2 : Complex.taylorCoeffZero φ 2 = ((Complex.taylorCoeffZero φ 2).re : ℂ) :=
    Complex.ext rfl (hφ.taylorCoeffZero_im_eq_zero 2)
  have h3 : Complex.taylorCoeffZero φ 3 = ((Complex.taylorCoeffZero φ 3).re : ℂ) :=
    Complex.ext rfl (hφ.taylorCoeffZero_im_eq_zero 3)
  exact theorem_1_eq hφ hf h1 h2 h3

end Papers.arxiv_1908_07350

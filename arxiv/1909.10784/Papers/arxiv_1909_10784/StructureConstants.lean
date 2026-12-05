module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylvain Ribault, "The non-rational limit of
   D-series minimal models", arXiv:1909.10784 (v4), https://arxiv.org/abs/1909.10784, DOI:
   https://doi.org/10.21468/SciPostPhysCore.3.1.002. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.DoubleGamma.Extension
public import Papers.arxiv_1909_10784.Spectrum

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Tactic

/-!
# Upsilon Function, Structure Constants, and the Sign Problem

Formalizes the Upsilon function $\Upsilon_\beta$, diagonal and non-diagonal two- and three-point
structure constants, and the sign-factor shift equations from Section 2.2 of Sylvain Ribault,
*"The non-rational limit of D-series minimal models"* (`arXiv:1909.10784v4`,
`SciPost Phys. Core 3, 002 (2020)`).

## Main declarations

* `Papers.arxiv_1909_10784.doubleGamma_eq_zero_iff`: exact pole-lattice vanishing criterion
  for `Complex.doubleGamma` when `0 < b`.
* `upsilon`, `upsilon_inv`, `upsilon_symm`, `upsilon_half_Q`, `upsilon_eq_zero_iff`: Zamolodchikov
  Upsilon function $\Upsilon_\beta(x) = (\Gamma_\beta(x)\Gamma_\beta(Q - x))^{-1}$ and its exact
  zero set (Eq. (2.24)).
* `twoPointDiag`, `twoPointNonDiag`, `threePointDiag`, `threePointNonDiag`: two- and three-point
  structure constants (Eqs. (2.21)–(2.23), (2.25)).
* `threePointDiag_comm₁₂`, `threePointDiag_comm₂₃`, `threePointDiag_neg₁`,
  `threePointDiag_eq_zero_of_lattice_sum`: full symmetry/evenness of `threePointDiag` and
  exact vanishing on the discrete tail arguments `P₂ ± (β r + β⁻¹ s - P₁)` (Section 4.2,
  preceding Eq. (4.11)).
* `threePointNonDiag_swap`, `threePointNonDiag_zero_left`: permutation sign (Section 2.2,
  following Eq. (2.25)) and specialization
  `C_{P₁,⟨0,s₂⟩,⟨0,s₃⟩} = σ(P₁) C_{P₁,P_{⟨0,s₂⟩},P_{⟨0,s₃⟩}}` (Eq. (2.27)).
* `signShift_fusion_exists`, `signShift_continuous_eq_zero`,
  `signShift_finite_dSeriesDiag_exists_of_mod_four`: explicit fusion-grid sign solution
  (Eq. (2.30)), impossibility of nonzero continuous solutions to `σ(P + β⁻¹) = σ(P)`,
  `σ(P + β) = -σ(P)` for irrational `β^2` (Section 2.2, "The sign problem"), and minimal-model
  finite-set existence (`q % 4 = 2`) vs. parity obstructions (Eq. (2.29)).

## Source correspondence

* Section 2.2 ("Two- and three-point structure constants" and "The sign problem"),
  Eqs. (2.21)–(2.30): structure constants, Upsilon zeros, shift equations, fusion-grid solution,
  minimal-model sign formula, and continuous impossibility.
* Section 4.2 ("Simplification and symmetrization"): zeros of `C_{P, P₁, P₂}` on the discrete
  tail lattice.

## Formalization notes

In Section 2.2 (Eq. (2.29) of `arXiv:1909.10784v4`), the formula
$\sigma(P_{\langle r,s\rangle}) = (-1)^{r/2}$ is well-defined and solves the shift equations and
evenness on the finite diagonal Kac momentum set whenever $q \equiv 2 \pmod 4$
(`dSeriesDiagIndex_even_r_of_mod_four`, `signShift_finite_dSeriesDiag_exists_of_mod_four`), but
fails $\sigma(-P) = \sigma(P)$ and fails to take values in $\{\pm 1\}$ whenever
$q \equiv 0 \pmod 4$ (where $r$ is odd, as witnessed on the finite diagonal Kac set of
`(p, q) = (3, 4)` by `erratum_eq_sdmm_finite_counterexample`). Globally on $\mathbb{R}$, any even
shift solution vanishes at $P_{\langle r,s\rangle}$ for all coprime odd $p$ and even $q$
(`dSeriesDiag_two_mul_kacMomentum_odd_shift`, `signShift_even_dSeriesDiag_eq_zero`).
-/

@[expose] public section

namespace Papers.arxiv_1909_10784

open scoped Topology

/-! ### 1. Exact zero/pole lattice of `Complex.doubleGamma` and `upsilon` -/

/-- For `0 < b`, `Complex.doubleGamma b z = 0` (the totalized value at poles of `Γ_b`) if and
only if `z = -(m * b + n * b⁻¹)` for some `m, n : ℕ`. -/
theorem doubleGamma_eq_zero_iff {b : ℝ} (hb : 0 < b) (z : ℂ) :
    Complex.doubleGamma b z = 0 ↔
      ∃ m n : ℕ, z = -(m : ℂ) * (b : ℂ) - (n : ℂ) * ((b⁻¹ : ℝ) : ℂ) := by
  constructor
  · intro hz
    by_contra! hne
    exact Complex.doubleGamma_ne_zero hb hne hz
  · rintro ⟨m, n, rfl⟩
    suffices hmn : ∀ m n : ℕ,
        Complex.doubleGamma b (-(m : ℂ) * (b : ℂ) - (n : ℂ) * ((b⁻¹ : ℝ) : ℂ)) = 0 from hmn m n
    intro m
    induction m with
    | zero =>
      intro n
      induction n with
      | zero =>
        rw [show -((0 : ℕ) : ℂ) * (b : ℂ) - ((0 : ℕ) : ℂ) * ((b⁻¹ : ℝ) : ℂ) = 0 by simp,
          Complex.doubleGamma_eq_mul_shift hb 0, Complex.doubleGammaShiftFactor_def,
          mul_zero, Complex.Gamma_zero, mul_zero, zero_mul, mul_zero]
      | succ n ih =>
        have hstep := Complex.doubleGamma_eq_mul_shift_inv hb
          (-((0 : ℕ) : ℂ) * (b : ℂ) - ((n + 1 : ℕ) : ℂ) * ((b⁻¹ : ℝ) : ℂ))
        have harg : -((0 : ℕ) : ℂ) * (b : ℂ) - ((n + 1 : ℕ) : ℂ) * ((b⁻¹ : ℝ) : ℂ) + (b⁻¹ : ℝ) =
            -((0 : ℕ) : ℂ) * (b : ℂ) - (n : ℂ) * ((b⁻¹ : ℝ) : ℂ) := by
          push_cast; ring
        rw [harg] at hstep
        rw [hstep, ih, zero_mul]
    | succ m ih =>
      intro n
      have hstep := Complex.doubleGamma_eq_mul_shift hb
        (-((m + 1 : ℕ) : ℂ) * (b : ℂ) - (n : ℂ) * ((b⁻¹ : ℝ) : ℂ))
      have harg : -((m + 1 : ℕ) : ℂ) * (b : ℂ) - (n : ℂ) * ((b⁻¹ : ℝ) : ℂ) + (b : ℂ) =
          -(m : ℂ) * (b : ℂ) - (n : ℂ) * ((b⁻¹ : ℝ) : ℂ) := by
        push_cast; ring
      rw [harg] at hstep
      rw [hstep, ih n, zero_mul]

/-- Zamolodchikov Upsilon function
`Υ_β(z) = (Γ_β(z) * Γ_β(β + β⁻¹ - z))⁻¹` (Section 2.2, following Eq. (2.22)). -/
noncomputable def upsilon (β : ℝ) (z : ℂ) : ℂ :=
  (Complex.doubleGamma β z * Complex.doubleGamma β (Complex.doubleGammaQ β - z))⁻¹

/-- Definitional formula for `upsilon`. -/
theorem upsilon_def (β : ℝ) (z : ℂ) :
    upsilon β z =
      (Complex.doubleGamma β z * Complex.doubleGamma β (Complex.doubleGammaQ β - z))⁻¹ :=
  rfl

@[simp, grind =]
theorem upsilon_inv (β : ℝ) (z : ℂ) : upsilon β⁻¹ z = upsilon β z := by
  simp [upsilon_def]

@[simp, grind =]
theorem upsilon_symm (β : ℝ) (z : ℂ) : upsilon β (Complex.doubleGammaQ β - z) = upsilon β z := by
  simp only [upsilon_def, sub_sub_cancel, mul_comm]

@[simp, grind =]
theorem upsilon_half_Q {β : ℝ} (hβ : 0 < β) :
    upsilon β (Complex.doubleGammaQ β / 2) = 1 := by
  rw [upsilon_def, show Complex.doubleGammaQ β - Complex.doubleGammaQ β / 2 =
    Complex.doubleGammaQ β / 2 by ring, Complex.doubleGamma_half_Q hβ]
  norm_num

/-- Exact zero characterization for `upsilon` (Eq. (2.24)): for `0 < β`,
`upsilon β (Q / 2 + x) = 0 ↔ x ∈ ± (β * (ℕ + 1/2) + β⁻¹ * (ℕ + 1/2))`. -/
theorem upsilon_eq_zero_iff {β : ℝ} (hβ : 0 < β) (x : ℂ) :
    upsilon β (Complex.doubleGammaQ β / 2 + x) = 0 ↔
      (∃ m n : ℕ, x = (β : ℂ) * ((m : ℂ) + 1 / 2) + ((β⁻¹ : ℝ) : ℂ) * ((n : ℂ) + 1 / 2)) ∨
        (∃ m n : ℕ, x = -((β : ℂ) * ((m : ℂ) + 1 / 2) + ((β⁻¹ : ℝ) : ℂ) * ((n : ℂ) + 1 / 2))) := by
  rw [upsilon_def, inv_eq_zero, mul_eq_zero, doubleGamma_eq_zero_iff hβ,
    doubleGamma_eq_zero_iff hβ]
  have hQ : Complex.doubleGammaQ β = (β : ℂ) + ((β⁻¹ : ℝ) : ℂ) := by
    rw [Complex.doubleGammaQ_def]; push_cast; rfl
  constructor
  · rintro (⟨m, n, hm⟩ | ⟨m, n, hm⟩)
    · refine Or.inr ⟨m, n, ?_⟩
      rw [hQ] at hm
      linear_combination hm
    · refine Or.inl ⟨m, n, ?_⟩
      rw [hQ] at hm
      linear_combination -hm
  · rintro (⟨m, n, rfl⟩ | ⟨m, n, rfl⟩)
    · refine Or.inr ⟨m, n, ?_⟩
      rw [hQ]; ring
    · refine Or.inl ⟨m, n, ?_⟩
      rw [hQ]; ring

/-! ### 2. Two- and three-point structure constants -/

/-- Diagonal two-point structure constant `B_P = ∏_± Υ_β(β ± 2P)` (Eq. (2.21)). -/
noncomputable def twoPointDiag (β : ℝ) (P : ℂ) : ℂ :=
  upsilon β ((β : ℂ) + 2 * P) * upsilon β ((β : ℂ) - 2 * P)

/-- Definitional formula for `twoPointDiag`. -/
theorem twoPointDiag_def (β : ℝ) (P : ℂ) :
    twoPointDiag β P = upsilon β ((β : ℂ) + 2 * P) * upsilon β ((β : ℂ) - 2 * P) := rfl

@[simp, grind =]
theorem twoPointDiag_neg (β : ℝ) (P : ℂ) : twoPointDiag β (-P) = twoPointDiag β P := by
  simp [twoPointDiag_def, sub_eq_add_neg, mul_comm]

/-- Non-diagonal two-point structure constant `B_{\langle r, s\rangle}` (Eq. (2.22))
indexed by `(m, n) : ℤ × ℤ` with `r = 2 * m` and `s = n + 1/2`. -/
noncomputable def twoPointNonDiag (β : ℝ) (m n : ℤ) : ℂ :=
  let r : ℂ := (2 * m : ℂ)
  let s : ℂ := (n : ℂ) + 1 / 2
  let P : ℂ := kacMomentum (β : ℂ) r s
  let Pbar : ℂ := kacMomentum (β : ℂ) (-r) s
  (-1 : ℂ) ^ (m * (2 * n + 1)) /
    (Complex.doubleGamma β ((β : ℂ) + 2 * P) * Complex.doubleGamma β ((β : ℂ) - 2 * P) *
      Complex.doubleGamma β (((β⁻¹ : ℝ) : ℂ) + 2 * Pbar) *
      Complex.doubleGamma β (((β⁻¹ : ℝ) : ℂ) - 2 * Pbar))

/-- Definitional formula for `twoPointNonDiag`. -/
theorem twoPointNonDiag_def (β : ℝ) (m n : ℤ) :
    twoPointNonDiag β m n =
      let P : ℂ := kacMomentum (β : ℂ) (2 * m) (n + 1 / 2)
      let Pbar : ℂ := kacMomentum (β : ℂ) (-(2 * m)) (n + 1 / 2)
      (-1 : ℂ) ^ (m * (2 * n + 1)) /
        (Complex.doubleGamma β ((β : ℂ) + 2 * P) * Complex.doubleGamma β ((β : ℂ) - 2 * P) *
          Complex.doubleGamma β (((β⁻¹ : ℝ) : ℂ) + 2 * Pbar) *
          Complex.doubleGamma β (((β⁻¹ : ℝ) : ℂ) - 2 * Pbar)) :=
  rfl

/-- Diagonal three-point structure constant `C_{P₁, P₂, P₃}` (Eq. (2.23)). -/
noncomputable def threePointDiag (β : ℝ) (P₁ P₂ P₃ : ℂ) : ℂ :=
  upsilon β (Complex.doubleGammaQ β / 2 + P₁ + P₂ + P₃) *
    upsilon β (Complex.doubleGammaQ β / 2 + P₁ + P₂ - P₃) *
    upsilon β (Complex.doubleGammaQ β / 2 + P₁ - P₂ + P₃) *
    upsilon β (Complex.doubleGammaQ β / 2 + P₁ - P₂ - P₃)

/-- Definitional formula for `threePointDiag`. -/
theorem threePointDiag_def (β : ℝ) (P₁ P₂ P₃ : ℂ) :
    threePointDiag β P₁ P₂ P₃ =
      upsilon β (Complex.doubleGammaQ β / 2 + P₁ + P₂ + P₃) *
        upsilon β (Complex.doubleGammaQ β / 2 + P₁ + P₂ - P₃) *
        upsilon β (Complex.doubleGammaQ β / 2 + P₁ - P₂ + P₃) *
        upsilon β (Complex.doubleGammaQ β / 2 + P₁ - P₂ - P₃) :=
  rfl

@[simp, grind =]
theorem threePointDiag_inv (β : ℝ) (P₁ P₂ P₃ : ℂ) :
    threePointDiag β⁻¹ P₁ P₂ P₃ = threePointDiag β P₁ P₂ P₃ := by
  simp [threePointDiag_def]

@[simp, grind =]
theorem threePointDiag_neg₃ (β : ℝ) (P₁ P₂ P₃ : ℂ) :
    threePointDiag β P₁ P₂ (-P₃) = threePointDiag β P₁ P₂ P₃ := by
  simp only [threePointDiag_def]
  have e1 : Complex.doubleGammaQ β / 2 + P₁ + P₂ + -P₃ =
      Complex.doubleGammaQ β / 2 + P₁ + P₂ - P₃ := by ring
  have e2 : Complex.doubleGammaQ β / 2 + P₁ + P₂ - -P₃ =
      Complex.doubleGammaQ β / 2 + P₁ + P₂ + P₃ := by ring
  have e3 : Complex.doubleGammaQ β / 2 + P₁ - P₂ + -P₃ =
      Complex.doubleGammaQ β / 2 + P₁ - P₂ - P₃ := by ring
  have e4 : Complex.doubleGammaQ β / 2 + P₁ - P₂ - -P₃ =
      Complex.doubleGammaQ β / 2 + P₁ - P₂ + P₃ := by ring
  rw [e1, e2, e3, e4]
  ring

@[simp, grind =]
theorem threePointDiag_neg₂ (β : ℝ) (P₁ P₂ P₃ : ℂ) :
    threePointDiag β P₁ (-P₂) P₃ = threePointDiag β P₁ P₂ P₃ := by
  simp only [threePointDiag_def]
  have e1 : Complex.doubleGammaQ β / 2 + P₁ + -P₂ + P₃ =
      Complex.doubleGammaQ β / 2 + P₁ - P₂ + P₃ := by ring
  have e2 : Complex.doubleGammaQ β / 2 + P₁ + -P₂ - P₃ =
      Complex.doubleGammaQ β / 2 + P₁ - P₂ - P₃ := by ring
  have e3 : Complex.doubleGammaQ β / 2 + P₁ - -P₂ + P₃ =
      Complex.doubleGammaQ β / 2 + P₁ + P₂ + P₃ := by ring
  have e4 : Complex.doubleGammaQ β / 2 + P₁ - -P₂ - P₃ =
      Complex.doubleGammaQ β / 2 + P₁ + P₂ - P₃ := by ring
  rw [e1, e2, e3, e4]
  ring

@[simp, grind =]
theorem threePointDiag_neg₁ (β : ℝ) (P₁ P₂ P₃ : ℂ) :
    threePointDiag β (-P₁) P₂ P₃ = threePointDiag β P₁ P₂ P₃ := by
  simp only [threePointDiag_def]
  have hsym (a b c : ℂ) :
      upsilon β (Complex.doubleGammaQ β / 2 + (-a) + b + c) =
        upsilon β (Complex.doubleGammaQ β / 2 + a - b - c) := by
    rw [← upsilon_symm β (Complex.doubleGammaQ β / 2 + a - b - c)]
    congr 1; ring
  have h1 := hsym P₁ P₂ P₃
  have h2 : upsilon β (Complex.doubleGammaQ β / 2 + (-P₁) + P₂ - P₃) =
      upsilon β (Complex.doubleGammaQ β / 2 + P₁ - P₂ + P₃) := by
    simpa [sub_eq_add_neg] using hsym P₁ P₂ (-P₃)
  have h3 : upsilon β (Complex.doubleGammaQ β / 2 + (-P₁) - P₂ + P₃) =
      upsilon β (Complex.doubleGammaQ β / 2 + P₁ + P₂ - P₃) := by
    simpa [sub_eq_add_neg] using hsym P₁ (-P₂) P₃
  have h4 : upsilon β (Complex.doubleGammaQ β / 2 + (-P₁) - P₂ - P₃) =
      upsilon β (Complex.doubleGammaQ β / 2 + P₁ + P₂ + P₃) := by
    simpa [sub_eq_add_neg] using hsym P₁ (-P₂) (-P₃)
  rw [h1, h2, h3, h4]
  ring

theorem threePointDiag_comm₂₃ (β : ℝ) (P₁ P₂ P₃ : ℂ) :
    threePointDiag β P₁ P₂ P₃ = threePointDiag β P₁ P₃ P₂ := by
  simp only [threePointDiag_def]
  have e1 : Complex.doubleGammaQ β / 2 + P₁ + P₂ + P₃ =
      Complex.doubleGammaQ β / 2 + P₁ + P₃ + P₂ := by ring
  have e2 : Complex.doubleGammaQ β / 2 + P₁ + P₂ - P₃ =
      Complex.doubleGammaQ β / 2 + P₁ - P₃ + P₂ := by ring
  have e3 : Complex.doubleGammaQ β / 2 + P₁ - P₂ + P₃ =
      Complex.doubleGammaQ β / 2 + P₁ + P₃ - P₂ := by ring
  have e4 : Complex.doubleGammaQ β / 2 + P₁ - P₂ - P₃ =
      Complex.doubleGammaQ β / 2 + P₁ - P₃ - P₂ := by ring
  rw [e1, e2, e3, e4]
  ring

theorem threePointDiag_comm₁₂ (β : ℝ) (P₁ P₂ P₃ : ℂ) :
    threePointDiag β P₁ P₂ P₃ = threePointDiag β P₂ P₁ P₃ := by
  simp only [threePointDiag_def]
  have e1 : Complex.doubleGammaQ β / 2 + P₁ + P₂ + P₃ =
      Complex.doubleGammaQ β / 2 + P₂ + P₁ + P₃ := by ring
  have e2 : Complex.doubleGammaQ β / 2 + P₁ + P₂ - P₃ =
      Complex.doubleGammaQ β / 2 + P₂ + P₁ - P₃ := by ring
  have e3 : upsilon β (Complex.doubleGammaQ β / 2 + P₁ - P₂ + P₃) =
      upsilon β (Complex.doubleGammaQ β / 2 + P₂ - P₁ - P₃) := by
    rw [← upsilon_symm β (Complex.doubleGammaQ β / 2 + P₂ - P₁ - P₃)]
    congr 1; ring
  have e4 : upsilon β (Complex.doubleGammaQ β / 2 + P₁ - P₂ - P₃) =
      upsilon β (Complex.doubleGammaQ β / 2 + P₂ - P₁ + P₃) := by
    rw [← upsilon_symm β (Complex.doubleGammaQ β / 2 + P₂ - P₁ + P₃)]
    congr 1; ring
  rw [e1, e2, e3, e4]
  ring

/-- Vanishing of `C_{P, P₁, P₂}` on the discrete tail arguments (Section 4.2, preceding
Eq. (4.11)): for `0 < β`, `m n : ℕ`, and `ε = 1 ∨ ε = -1`,
`threePointDiag β (P₂ + ε * (β * (m + 1/2) + β⁻¹ * (n + 1/2) - P₁)) P₁ P₂ = 0`. -/
theorem threePointDiag_eq_zero_of_lattice_sum {β : ℝ} (hβ : 0 < β) (P₁ P₂ : ℂ) (m n : ℕ)
    {ε : ℂ} (hε : ε = 1 ∨ ε = -1) :
    threePointDiag β
      (P₂ + ε * ((β : ℂ) * ((m : ℂ) + 1 / 2) + ((β⁻¹ : ℝ) : ℂ) * ((n : ℂ) + 1 / 2) - P₁))
      P₁ P₂ = 0 := by
  rw [threePointDiag_def]
  rcases hε with rfl | rfl
  · have harg : Complex.doubleGammaQ β / 2 +
        (P₂ + 1 * ((β : ℂ) * ((m : ℂ) + 1 / 2) + ((β⁻¹ : ℝ) : ℂ) * ((n : ℂ) + 1 / 2) - P₁)) +
        P₁ - P₂ = Complex.doubleGammaQ β / 2 +
        ((β : ℂ) * ((m : ℂ) + 1 / 2) + ((β⁻¹ : ℝ) : ℂ) * ((n : ℂ) + 1 / 2)) := by ring
    have hz : upsilon β (Complex.doubleGammaQ β / 2 +
        ((β : ℂ) * ((m : ℂ) + 1 / 2) + ((β⁻¹ : ℝ) : ℂ) * ((n : ℂ) + 1 / 2))) = 0 :=
      (upsilon_eq_zero_iff hβ _).mpr (Or.inl ⟨m, n, rfl⟩)
    rw [harg, hz, mul_zero, zero_mul, zero_mul]
  · have harg : Complex.doubleGammaQ β / 2 +
        (P₂ + -1 * ((β : ℂ) * ((m : ℂ) + 1 / 2) + ((β⁻¹ : ℝ) : ℂ) * ((n : ℂ) + 1 / 2) - P₁)) -
        P₁ - P₂ = Complex.doubleGammaQ β / 2 +
        -((β : ℂ) * ((m : ℂ) + 1 / 2) + ((β⁻¹ : ℝ) : ℂ) * ((n : ℂ) + 1 / 2)) := by ring
    have hz : upsilon β (Complex.doubleGammaQ β / 2 +
        -((β : ℂ) * ((m : ℂ) + 1 / 2) + ((β⁻¹ : ℝ) : ℂ) * ((n : ℂ) + 1 / 2))) = 0 :=
      (upsilon_eq_zero_iff hβ _).mpr (Or.inr ⟨m, n, rfl⟩)
    rw [harg, hz, mul_zero]

/-- Non-diagonal three-point structure constant `C_{P₁, ⟨r₂, s₂⟩, ⟨r₃, s₃⟩}` (Eq. (2.25)),
parametrized by `rᵢ = 2 * mᵢ` and `sᵢ = nᵢ + 1/2`. -/
noncomputable def threePointNonDiag (β : ℝ) (σ : ℂ → ℂ) (P₁ : ℂ) (m₂ n₂ m₃ n₃ : ℤ) : ℂ :=
  let P₂ : ℂ := kacMomentum (β : ℂ) (2 * m₂) (n₂ + 1 / 2)
  let P₃ : ℂ := kacMomentum (β : ℂ) (2 * m₃) (n₃ + 1 / 2)
  let P2bar : ℂ := kacMomentum (β : ℂ) (-(2 * m₂)) (n₂ + 1 / 2)
  let P3bar : ℂ := kacMomentum (β : ℂ) (-(2 * m₃)) (n₃ + 1 / 2)
  let prod₁ : ℂ :=
    Complex.doubleGamma β (Complex.doubleGammaQ β / 2 + P₁ + P₂ + P₃) *
      Complex.doubleGamma β (Complex.doubleGammaQ β / 2 + P₁ + P₂ - P₃) *
      Complex.doubleGamma β (Complex.doubleGammaQ β / 2 + P₁ - P₂ + P₃) *
      Complex.doubleGamma β (Complex.doubleGammaQ β / 2 + P₁ - P₂ - P₃)
  let prod₂ : ℂ :=
    Complex.doubleGamma β (Complex.doubleGammaQ β / 2 - P₁ + P2bar + P3bar) *
      Complex.doubleGamma β (Complex.doubleGammaQ β / 2 - P₁ + P2bar - P3bar) *
      Complex.doubleGamma β (Complex.doubleGammaQ β / 2 - P₁ - P2bar + P3bar) *
      Complex.doubleGamma β (Complex.doubleGammaQ β / 2 - P₁ - P2bar - P3bar)
  (-1 : ℂ) ^ (m₂ * (2 * n₃ + 1)) * σ P₁ / (prod₁ * prod₂)

/-- Definitional formula for `threePointNonDiag`. -/
theorem threePointNonDiag_def (β : ℝ) (σ : ℂ → ℂ) (P₁ : ℂ) (m₂ n₂ m₃ n₃ : ℤ) :
    threePointNonDiag β σ P₁ m₂ n₂ m₃ n₃ =
      let P₂ : ℂ := kacMomentum (β : ℂ) (2 * m₂) (n₂ + 1 / 2)
      let P₃ : ℂ := kacMomentum (β : ℂ) (2 * m₃) (n₃ + 1 / 2)
      let P2bar : ℂ := kacMomentum (β : ℂ) (-(2 * m₂)) (n₂ + 1 / 2)
      let P3bar : ℂ := kacMomentum (β : ℂ) (-(2 * m₃)) (n₃ + 1 / 2)
      (-1 : ℂ) ^ (m₂ * (2 * n₃ + 1)) * σ P₁ /
        ((Complex.doubleGamma β (Complex.doubleGammaQ β / 2 + P₁ + P₂ + P₃) *
          Complex.doubleGamma β (Complex.doubleGammaQ β / 2 + P₁ + P₂ - P₃) *
          Complex.doubleGamma β (Complex.doubleGammaQ β / 2 + P₁ - P₂ + P₃) *
          Complex.doubleGamma β (Complex.doubleGammaQ β / 2 + P₁ - P₂ - P₃)) *
         (Complex.doubleGamma β (Complex.doubleGammaQ β / 2 - P₁ + P2bar + P3bar) *
          Complex.doubleGamma β (Complex.doubleGammaQ β / 2 - P₁ + P2bar - P3bar) *
          Complex.doubleGamma β (Complex.doubleGammaQ β / 2 - P₁ - P2bar + P3bar) *
          Complex.doubleGamma β (Complex.doubleGammaQ β / 2 - P₁ - P2bar - P3bar))) :=
  rfl

/-- Permutation symmetry of `threePointNonDiag` (Section 2.2, following Eq. (2.25)):
`C_{P₁, ⟨r₂, s₂⟩, ⟨r₃, s₃⟩} = (-1)^{r₂ s₂ + r₃ s₃} C_{P₁, ⟨r₃, s₃⟩, ⟨r₂, s₂⟩}`. -/
theorem threePointNonDiag_swap (β : ℝ) (σ : ℂ → ℂ) (P₁ : ℂ) (m₂ n₂ m₃ n₃ : ℤ) :
    threePointNonDiag β σ P₁ m₂ n₂ m₃ n₃ =
      (-1 : ℂ) ^ (m₂ * (2 * n₂ + 1) + m₃ * (2 * n₃ + 1)) *
        threePointNonDiag β σ P₁ m₃ n₃ m₂ n₂ := by
  dsimp only [threePointNonDiag]
  set P₂ : ℂ := kacMomentum (β : ℂ) (2 * m₂) (n₂ + 1 / 2)
  set P₃ : ℂ := kacMomentum (β : ℂ) (2 * m₃) (n₃ + 1 / 2)
  set P2bar : ℂ := kacMomentum (β : ℂ) (-(2 * m₂)) (n₂ + 1 / 2)
  set P3bar : ℂ := kacMomentum (β : ℂ) (-(2 * m₃)) (n₃ + 1 / 2)
  have e1 (a b c : ℂ) : a + b + c = a + c + b := by ring
  have e2 (a b c : ℂ) : a + b - c = a - c + b := by ring
  have e3 (a b c : ℂ) : a - b + c = a + c - b := by ring
  have e4 (a b c : ℂ) : a - b - c = a - c - b := by ring
  have hprod₁ :
      Complex.doubleGamma β (Complex.doubleGammaQ β / 2 + P₁ + P₂ + P₃) *
        Complex.doubleGamma β (Complex.doubleGammaQ β / 2 + P₁ + P₂ - P₃) *
        Complex.doubleGamma β (Complex.doubleGammaQ β / 2 + P₁ - P₂ + P₃) *
        Complex.doubleGamma β (Complex.doubleGammaQ β / 2 + P₁ - P₂ - P₃) =
      Complex.doubleGamma β (Complex.doubleGammaQ β / 2 + P₁ + P₃ + P₂) *
        Complex.doubleGamma β (Complex.doubleGammaQ β / 2 + P₁ + P₃ - P₂) *
        Complex.doubleGamma β (Complex.doubleGammaQ β / 2 + P₁ - P₃ + P₂) *
        Complex.doubleGamma β (Complex.doubleGammaQ β / 2 + P₁ - P₃ - P₂) := by
    rw [e1 (Complex.doubleGammaQ β / 2 + P₁) P₂ P₃,
      e2 (Complex.doubleGammaQ β / 2 + P₁) P₂ P₃,
      e3 (Complex.doubleGammaQ β / 2 + P₁) P₂ P₃,
      e4 (Complex.doubleGammaQ β / 2 + P₁) P₂ P₃]
    ring
  have hprod₂ :
      Complex.doubleGamma β (Complex.doubleGammaQ β / 2 - P₁ + P2bar + P3bar) *
        Complex.doubleGamma β (Complex.doubleGammaQ β / 2 - P₁ + P2bar - P3bar) *
        Complex.doubleGamma β (Complex.doubleGammaQ β / 2 - P₁ - P2bar + P3bar) *
        Complex.doubleGamma β (Complex.doubleGammaQ β / 2 - P₁ - P2bar - P3bar) =
      Complex.doubleGamma β (Complex.doubleGammaQ β / 2 - P₁ + P3bar + P2bar) *
        Complex.doubleGamma β (Complex.doubleGammaQ β / 2 - P₁ + P3bar - P2bar) *
        Complex.doubleGamma β (Complex.doubleGammaQ β / 2 - P₁ - P3bar + P2bar) *
        Complex.doubleGamma β (Complex.doubleGammaQ β / 2 - P₁ - P3bar - P2bar) := by
    rw [e1 (Complex.doubleGammaQ β / 2 - P₁) P2bar P3bar,
      e2 (Complex.doubleGammaQ β / 2 - P₁) P2bar P3bar,
      e3 (Complex.doubleGammaQ β / 2 - P₁) P2bar P3bar,
      e4 (Complex.doubleGammaQ β / 2 - P₁) P2bar P3bar]
    ring
  have hsign : (-1 : ℂ) ^ (m₂ * (2 * n₃ + 1)) =
      (-1 : ℂ) ^ (m₂ * (2 * n₂ + 1) + m₃ * (2 * n₃ + 1)) * (-1 : ℂ) ^ (m₃ * (2 * n₂ + 1)) := by
    rw [← zpow_add₀ (by norm_num)]
    have hpow : m₂ * (2 * n₂ + 1) + m₃ * (2 * n₃ + 1) + m₃ * (2 * n₂ + 1) =
        m₂ * (2 * n₃ + 1) + 2 * ((m₂ + m₃) * (n₂ - n₃) + m₃ * (2 * n₃ + 1)) := by ring
    have h2pow : (-1 : ℂ) ^ (2 * ((m₂ + m₃) * (n₂ - n₃) + m₃ * (2 * n₃ + 1))) = 1 := by
      rw [zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
    rw [hpow, zpow_add₀ (by norm_num), h2pow, mul_one]
  rw [hprod₁, hprod₂, hsign]
  ring

/-- Coincidence identity (Eq. (2.27)):
`C_{P₁, ⟨0, s₂⟩, ⟨0, s₃⟩} = σ(P₁) * C_{P₁, P_{\langle 0, s₂\rangle}, P_{\langle 0, s₃\rangle}}`. -/
theorem threePointNonDiag_zero_left (β : ℝ) (σ : ℂ → ℂ) (P₁ : ℂ) (n₂ n₃ : ℤ) :
    threePointNonDiag β σ P₁ 0 n₂ 0 n₃ =
      σ P₁ * threePointDiag β P₁ (kacMomentum (β : ℂ) 0 (n₂ + 1 / 2))
        (kacMomentum (β : ℂ) 0 (n₃ + 1 / 2)) := by
  dsimp only [threePointNonDiag]
  rw [threePointDiag_def, upsilon_def, upsilon_def, upsilon_def, upsilon_def]
  simp only [Int.cast_zero, mul_zero, zero_mul, neg_zero, zpow_zero, one_mul]
  set P₂ := kacMomentum (β : ℂ) 0 ((n₂ : ℂ) + 1 / 2)
  set P₃ := kacMomentum (β : ℂ) 0 ((n₃ : ℂ) + 1 / 2)
  have hq1 : Complex.doubleGammaQ β - (Complex.doubleGammaQ β / 2 + P₁ + P₂ + P₃) =
      Complex.doubleGammaQ β / 2 - P₁ - P₂ - P₃ := by ring
  have hq2 : Complex.doubleGammaQ β - (Complex.doubleGammaQ β / 2 + P₁ + P₂ - P₃) =
      Complex.doubleGammaQ β / 2 - P₁ - P₂ + P₃ := by ring
  have hq3 : Complex.doubleGammaQ β - (Complex.doubleGammaQ β / 2 + P₁ - P₂ + P₃) =
      Complex.doubleGammaQ β / 2 - P₁ + P₂ - P₃ := by ring
  have hq4 : Complex.doubleGammaQ β - (Complex.doubleGammaQ β / 2 + P₁ - P₂ - P₃) =
      Complex.doubleGammaQ β / 2 - P₁ + P₂ + P₃ := by ring
  rw [hq1, hq2, hq3, hq4]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-! ### 3. Shift equations, fusion-grid solution, continuous impossibility, and Eq. (2.29) -/

/-- Sign-factor shift equations (Eq. (2.26)):
`σ(P + β⁻¹) = σ(P)` and `σ(P + β) = -σ(P)`. -/
def IsSignShiftEq (β : ℝ) (σ : ℝ → ℂ) : Prop :=
  ∀ P : ℝ, σ (P + β⁻¹) = σ P ∧ σ (P + β) = -σ P

/-- Explicit fusion-product solution (Eq. (2.30)): when `0 < β` and
`Irrational (β ^ 2)`, the map `P₂ + r * β + s * β⁻¹ ↦ (-1)^r` is well-defined on the
shifted lattice `{P₂ + r * β + s * β⁻¹ | r, s : ℤ}` and satisfies the shift equations. -/
theorem signShift_fusion_exists {β : ℝ} (hβ : 0 < β) (hirr : Irrational (β ^ 2)) (P₂ : ℝ) :
    ∃ σ : ℝ → ℂ, (∀ r s : ℤ, σ (P₂ + r * β + s * β⁻¹) = (-1 : ℂ) ^ r) ∧
      (∀ P ∈ {x : ℝ | ∃ r s : ℤ, x = P₂ + r * β + s * β⁻¹},
        σ (P + β⁻¹) = σ P ∧ σ (P + β) = -σ P) := by
  classical
  let σ : ℝ → ℂ := fun x ↦
    if h : ∃ r s : ℤ, x = P₂ + r * β + s * β⁻¹ then (-1 : ℂ) ^ h.choose else 0
  have hinj : ∀ r₁ s₁ r₂ s₂ : ℤ,
      P₂ + r₁ * β + s₁ * β⁻¹ = P₂ + r₂ * β + s₂ * β⁻¹ → r₁ = r₂ ∧ s₁ = s₂ := by
    intro r₁ s₁ r₂ s₂ heq
    have hdiff : ((r₁ - r₂ : ℤ) : ℝ) * β ^ 2 = ((s₂ - s₁ : ℤ) : ℝ) := by
      have h1 : ((r₁ - r₂ : ℤ) : ℝ) * β = ((s₂ - s₁ : ℤ) : ℝ) * β⁻¹ := by
        push_cast; linarith
      have h2 := congrArg (fun t ↦ t * β) h1
      rw [mul_assoc, ← sq, mul_assoc, inv_mul_cancel₀ hβ.ne', mul_one] at h2
      exact h2
    have hr : r₁ = r₂ := by
      by_contra hne
      have hneR : ((r₁ - r₂ : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (sub_ne_zero.mpr hne)
      have hrat : β ^ 2 = (((s₂ - s₁ : ℤ) : ℚ) / ((r₁ - r₂ : ℤ) : ℚ) : ℚ) := by
        push_cast at hdiff hneR ⊢
        exact eq_div_of_mul_eq hneR (by linear_combination hdiff)
      exact hirr.ne_rat _ hrat
    subst hr
    simp only [sub_self, Int.cast_zero, zero_mul] at hdiff
    have hs : s₁ = s₂ := by
      have hsz : ((s₂ - s₁ : ℤ) : ℝ) = 0 := hdiff.symm
      have : s₂ - s₁ = 0 := by exact_mod_cast hsz
      omega
    exact ⟨rfl, hs⟩
  have hval : ∀ r s : ℤ, σ (P₂ + r * β + s * β⁻¹) = (-1 : ℂ) ^ r := by
    intro r s
    have hex : ∃ r' s' : ℤ, P₂ + r * β + s * β⁻¹ = P₂ + r' * β + s' * β⁻¹ := ⟨r, s, rfl⟩
    simp only [σ, hex, ↓reduceDIte]
    have hspec := hex.choose_spec
    have hreq : hex.choose = r :=
      (hinj hex.choose hspec.choose r s hspec.choose_spec.symm).1
    rw [hreq]
  refine ⟨σ, hval, ?_⟩
  rintro P ⟨r, s, rfl⟩
  constructor
  · rw [show P₂ + r * β + s * β⁻¹ + β⁻¹ = P₂ + r * β + (s + 1 : ℤ) * β⁻¹ by push_cast; ring,
      hval, hval]
  · rw [show P₂ + r * β + s * β⁻¹ + β = P₂ + (r + 1 : ℤ) * β + s * β⁻¹ by push_cast; ring,
      hval, hval, zpow_add₀ (by norm_num), zpow_one]
    ring

/-- **Impossibility of nonzero continuous shift solutions** (Section 2.2, "The sign problem"):
if `0 < β`, `Irrational (β ^ 2)`, and `σ : ℝ → ℂ` is continuous on `(0, ∞)` and satisfies
`σ(P + β⁻¹) = σ(P)` and `σ(P + β) = -σ(P)` for all `P > 0`, then `σ(P) = 0` for all `P > 0`. -/
theorem signShift_continuous_eq_zero {β : ℝ} (hβ : 0 < β) (hirr : Irrational (β ^ 2))
    {σ : ℝ → ℂ} (hcont : ContinuousOn σ (Set.Ioi 0))
    (hshift : ∀ P : ℝ, 0 < P → σ (P + β⁻¹) = σ P ∧ σ (P + β) = -σ P) :
    ∀ P : ℝ, 0 < P → σ P = 0 := by
  have hirr2 : Irrational ((2 * β) / β⁻¹) := by
    have heq : (2 * β) / β⁻¹ = ((2 : ℕ) : ℝ) * β ^ 2 := by push_cast; field_simp [hβ.ne']
    rw [heq]
    exact hirr.natCast_mul (by decide : (2 : ℕ) ≠ 0)
  have h2β_pos : 0 < 2 * β := by positivity
  have hbi_pos : 0 < β⁻¹ := inv_pos.mpr hβ
  have hd_even : ∀ x₀ : ℝ, Dense {x : ℝ | ∃ m n : ℕ, x = x₀ + (m : ℝ) * (2 * β) - (n : ℝ) * β⁻¹} :=
    dense_add_nat_smul_sub_nat_smul_of_irrational h2β_pos hbi_pos hirr2
  have hstep_pos : ∀ (x₀ : ℝ) (m n : ℕ), 0 < x₀ →
      0 < x₀ + (m : ℝ) * (2 * β) → σ (x₀ + (m : ℝ) * (2 * β)) = σ x₀ := by
    intro x₀ m _ hx₀ _
    induction m with
    | zero => simp
    | succ m ih =>
      have hx_m : 0 < x₀ + (m : ℝ) * (2 * β) := by positivity
      have h1 := (hshift (x₀ + (m : ℝ) * (2 * β)) hx_m).2
      have h2 := (hshift (x₀ + (m : ℝ) * (2 * β) + β) (by positivity)).2
      rw [show x₀ + ((m + 1 : ℕ) : ℝ) * (2 * β) = x₀ + (m : ℝ) * (2 * β) + β + β by
        push_cast; ring, h2, h1, neg_neg, ih hx_m]
  have hstep_sub : ∀ (y₀ : ℝ) (n : ℕ), 0 < y₀ - (n : ℝ) * β⁻¹ →
      σ (y₀ - (n : ℝ) * β⁻¹) = σ y₀ := by
    intro y₀ n hy
    induction n with
    | zero => simp
    | succ n ih =>
      have hy_n : 0 < y₀ - (n : ℝ) * β⁻¹ := by
        have hle : (n : ℝ) * β⁻¹ ≤ ((n + 1 : ℕ) : ℝ) * β⁻¹ := by
          gcongr; simp
        linarith
      have hy_next : 0 < y₀ - ((n + 1 : ℕ) : ℝ) * β⁻¹ := hy
      have h1 := (hshift (y₀ - ((n + 1 : ℕ) : ℝ) * β⁻¹) hy_next).1
      rw [show y₀ - ((n + 1 : ℕ) : ℝ) * β⁻¹ + β⁻¹ = y₀ - (n : ℝ) * β⁻¹ by
        push_cast; ring] at h1
      rw [← h1, ih hy_n]
  intro P hP
  have heq_const : ∀ x > 0, σ x = σ P := by
    intro x hx
    let S := {y : ℝ | ∃ m n : ℕ, y = P + (m : ℝ) * (2 * β) - (n : ℝ) * β⁻¹}
    have hdense := hd_even P
    have hmem_val : ∀ y ∈ S ∩ Set.Ioi 0, σ y = σ P := by
      rintro y ⟨⟨m, n, rfl⟩, hy_pos⟩
      have hm_pos : 0 < P + (m : ℝ) * (2 * β) := by positivity
      rw [hstep_sub (P + (m : ℝ) * (2 * β)) n hy_pos, hstep_pos P m n hP hm_pos]
    have hlim : ∃ seq : ℕ → ℝ, (∀ k, seq k ∈ S ∩ Set.Ioi 0) ∧
        Filter.Tendsto seq Filter.atTop (𝓝 x) := by
      have hsub : ∀ k : ℕ, ∃ y ∈ S ∩ Set.Ioi 0, y ∈ Metric.ball x (1 / ((k : ℝ) + 1)) := by
        intro k
        have hopen : IsOpen (Metric.ball x (1 / ((k : ℝ) + 1)) ∩ Set.Ioi 0) :=
          Metric.isOpen_ball.inter isOpen_Ioi
        have hne : (Metric.ball x (1 / ((k : ℝ) + 1)) ∩ Set.Ioi 0).Nonempty :=
          ⟨x, Metric.mem_ball_self (by positivity), hx⟩
        obtain ⟨y, hyball, hyS⟩ := hdense.inter_open_nonempty _ hopen hne
        exact ⟨y, ⟨hyS, hyball.2⟩, hyball.1⟩
      choose seq hseq1 hseq2 using hsub
      refine ⟨seq, hseq1, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      exact ⟨N, fun k hk ↦ (Metric.mem_ball.mp (hseq2 k)).trans_le (le_trans
        (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1))
        hN.le)⟩
    rcases hlim with ⟨seq, hseq_mem, hseq_tend⟩
    have hcont_at : Filter.Tendsto (fun k ↦ σ (seq k)) Filter.atTop (𝓝 (σ x)) :=
      (hcont.continuousAt (isOpen_Ioi.mem_nhds hx)).tendsto.comp hseq_tend
    have hconst_seq : (fun k ↦ σ (seq k)) = fun _ ↦ σ P := funext fun k ↦ hmem_val _ (hseq_mem k)
    rw [hconst_seq] at hcont_at
    exact (tendsto_const_nhds_iff.mp hcont_at).symm
  have hPβ : σ (P + β) = σ P := heq_const (P + β) (by positivity)
  have hneg : σ (P + β) = -σ P := (hshift P hP).2
  have h2 : (2 : ℂ) * σ P = 0 := by
    calc (2 : ℂ) * σ P = σ P + σ P := by ring
      _ = σ (P + β) - -σ P := by rw [hPβ]; ring
      _ = 0 := by rw [hneg]; ring
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private theorem odd_p_mem_half_add_int {p : ℕ} (hp : Odd p) {y : ℝ} :
    (∃ l : ℤ, y = l + (p : ℝ) / 2) ↔ ∃ s : ℤ, y = s + 1 / 2 := by
  rcases hp with ⟨m₀, rfl⟩
  have hp2 : ((2 * m₀ + 1 : ℕ) : ℝ) / 2 = (m₀ : ℝ) + 1 / 2 := by push_cast; ring
  constructor
  · rintro ⟨l, rfl⟩
    exact ⟨l + m₀, by rw [hp2]; push_cast; ring⟩
  · rintro ⟨s, rfl⟩
    exact ⟨s - m₀, by rw [hp2]; push_cast; ring⟩

/-- Lattice-shift parity obstruction for D-series minimal models (Eq. (2.29)):
if `p, q` are coprime with `Odd p`, `Even q`, `0 < β`, `β^2 = p / q`, and
`(r, s) ∈ dSeriesDiagIndex p q`, then `2 * P_{\langle r, s\rangle} = m * β + n * β⁻¹` for
integers `m, n` with `Odd m` (so `signShift_even_dSeriesDiag_eq_zero` forces any global even
shift solution `σ : ℝ → ℂ` to vanish at `P_{\langle r, s\rangle}`). -/
theorem dSeriesDiag_two_mul_kacMomentum_odd_shift {p q : ℕ} (hp : Odd p) (hq : Even q)
    (hcop : Nat.Coprime p q) {β : ℝ} (hβ : 0 < β) (hsq : β ^ 2 = (p : ℝ) / q)
    {r s : ℝ} (hrs : (r, s) ∈ dSeriesDiagIndex p q) :
    ∃ (m n : ℤ), Odd m ∧ 2 * kacMomentumReal β r s = (m : ℝ) * β + (n : ℝ) * β⁻¹ := by
  have hdiag := (Set.ext_iff.mp (dSeriesDiagIndex_eq_of_odd_even hp hq) (r, s)).mp hrs
  rcases hdiag with ⟨hkac, k, hr_eq⟩
  rcases (odd_p_mem_half_add_int hp).mp hkac.2.2.2.1 with ⟨sz, hs_eq⟩
  rcases hq with ⟨k₀, rfl⟩
  have hk₀_ne : (k₀ : ℝ) ≠ 0 := by
    intro hk0
    have hk0n : k₀ = 0 := by exact_mod_cast hk0
    subst hk0n
    rw [mem_kacTable_iff] at hkac
    have hlt := hkac.2.1
    have hgt := hkac.2.2.1
    simp only [zero_add, Nat.cast_zero, zero_div, neg_zero] at hlt hgt
    linarith
  have hr_int : r = ((2 * k + 1 + (p : ℤ) * (k₀ : ℤ) : ℤ) : ℝ) := by
    dsimp only at hr_eq; rw [hr_eq]; push_cast; ring
  have hq_pos : 0 < ((k₀ + k₀ : ℕ) : ℝ) := by
    have : k₀ ≠ 0 := fun h ↦ hk₀_ne (by simp [h])
    positivity
  have hbez := Int.gcd_eq_gcd_ab (p : ℤ) ((k₀ + k₀ : ℕ) : ℤ)
  have hgcd1 : Int.gcd (p : ℤ) ((k₀ + k₀ : ℕ) : ℤ) = 1 := by
    rw [Int.gcd_natCast_natCast]
    exact hcop.gcd_eq_one
  rw [hgcd1, Nat.cast_one] at hbez
  let rz : ℤ := 2 * k + 1 + (p : ℤ) * (k₀ : ℤ)
  let N : ℤ := rz * (p : ℤ) - (2 * sz + 1) * (k₀ : ℤ)
  have hN_odd : Odd N := by
    rcases hp with ⟨j, rfl⟩
    refine ⟨2 * k * (j : ℤ) + k + (j : ℤ) + 2 * (j : ℤ) * (k₀ : ℤ) +
      2 * (j : ℤ) ^ 2 * (k₀ : ℤ) - sz * (k₀ : ℤ), ?_⟩
    dsimp only [N, rz]; push_cast; ring
  let u : ℤ := Int.gcdA (p : ℤ) ((k₀ + k₀ : ℕ) : ℤ)
  let v : ℤ := Int.gcdB (p : ℤ) ((k₀ + k₀ : ℕ) : ℤ)
  have hu_odd : Odd u := by
    have hbez' : (p : ℤ) * u + (2 * (k₀ : ℤ)) * v = 1 := by
      dsimp only [u, v]
      push_cast at hbez ⊢
      linarith [hbez]
    rcases Int.even_or_odd u with ⟨t, ht⟩ | hu
    · rw [ht] at hbez'
      have : 2 * ((p : ℤ) * t + (k₀ : ℤ) * v) = 1 := by linear_combination hbez'
      omega
    · exact hu
  refine ⟨N * u, N * v, hN_odd.mul hu_odd, ?_⟩
  have hrel : (p : ℝ) * β⁻¹ = ((k₀ + k₀ : ℕ) : ℝ) * β := by
    have h2 : β ^ 2 * ((k₀ + k₀ : ℕ) : ℝ) = (p : ℝ) := by rw [hsq, div_mul_cancel₀ _ hq_pos.ne']
    calc (p : ℝ) * β⁻¹ = (β ^ 2 * ((k₀ + k₀ : ℕ) : ℝ)) * β⁻¹ := by rw [h2]
      _ = ((k₀ + k₀ : ℕ) : ℝ) * (β * (β * β⁻¹)) := by ring
      _ = ((k₀ + k₀ : ℕ) : ℝ) * β := by rw [mul_inv_cancel₀ hβ.ne', mul_one]
  have h1 : (p : ℝ) * (2 * kacMomentumReal β r s) = (N : ℝ) * β := by
    dsimp only at hs_eq
    rw [kacMomentumReal_def, hr_int, hs_eq]
    have hs_rew : ((sz : ℝ) + 1 / 2) = (2 * (sz : ℝ) + 1) / 2 := by ring
    rw [hs_rew]
    calc (p : ℝ) * (2 * ((β * (rz : ℝ) - (2 * (sz : ℝ) + 1) / 2 / β) / 2))
        = (rz : ℝ) * ((p : ℝ) * β) - (2 * (sz : ℝ) + 1) / 2 * ((p : ℝ) * β⁻¹) := by ring
      _ = (rz : ℝ) * ((p : ℝ) * β) - (2 * (sz : ℝ) + 1) / 2 * (((k₀ + k₀ : ℕ) : ℝ) * β) := by
          rw [hrel]
      _ = (N : ℝ) * β := by dsimp only [N]; push_cast; ring
  have hp_pos : (0 : ℝ) < (p : ℝ) := by
    rcases hp with ⟨j, rfl⟩; positivity
  have hbezR : (p : ℝ) * (u : ℝ) + ((k₀ + k₀ : ℕ) : ℝ) * (v : ℝ) = 1 := by
    exact_mod_cast hbez.symm
  have hN_split : (N : ℝ) * β = (p : ℝ) * ((N * u : ℤ) * β + (N * v : ℤ) * β⁻¹) := by
    calc (N : ℝ) * β = (N : ℝ) * ((p : ℝ) * (u : ℝ) + ((k₀ + k₀ : ℕ) : ℝ) * (v : ℝ)) * β := by
          rw [hbezR, mul_one]
      _ = (p : ℝ) * ((N : ℝ) * (u : ℝ) * β) + (N : ℝ) * (v : ℝ) * (((k₀ + k₀ : ℕ) : ℝ) * β) := by
          ring
      _ = (p : ℝ) * ((N : ℝ) * (u : ℝ) * β) + (N : ℝ) * (v : ℝ) * ((p : ℝ) * β⁻¹) := by
          rw [hrel]
      _ = (p : ℝ) * ((N * u : ℤ) * β + (N * v : ℤ) * β⁻¹) := by
          push_cast; ring
  exact mul_left_cancel₀ hp_pos.ne' (h1.trans hN_split)

/-- Global obstruction on `ℝ` for Eq. (2.29): no function `σ : ℝ → ℂ` satisfying
`IsSignShiftEq β σ` and `σ (-P) = σ P` can be nonzero on the minimal-model diagonal momentum
`P_{\langle r, s\rangle}` (in particular, `σ` vanishes on `dSeriesDiagIndex 3 4`). -/
theorem signShift_even_dSeriesDiag_eq_zero {p q : ℕ} (hp : Odd p) (hq : Even q)
    (hcop : Nat.Coprime p q) {β : ℝ} (hβ : 0 < β) (hsq : β ^ 2 = (p : ℝ) / q)
    {σ : ℝ → ℂ} (hshift : IsSignShiftEq β σ) (heven : ∀ P : ℝ, σ (-P) = σ P)
    {r s : ℝ} (hrs : (r, s) ∈ dSeriesDiagIndex p q) :
    σ (kacMomentumReal β r s) = 0 := by
  rcases dSeriesDiag_two_mul_kacMomentum_odd_shift hp hq hcop hβ hsq hrs with ⟨m, n, hm, hdiff⟩
  have hstep_b : ∀ (P : ℝ) (k : ℤ), σ (P + (k : ℝ) * β) = (-1 : ℂ) ^ k * σ P := by
    intro P k
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih =>
      have harg : P + (((k : ℤ) + 1 : ℤ) : ℝ) * β = (P + ((k : ℤ) : ℝ) * β) + β := by
        push_cast; ring
      rw [harg, (hshift _).2, ih, zpow_add₀ (by norm_num), zpow_one]
      ring
    | pred k ih =>
      have h1 := (hshift (P + (-(k : ℤ) - 1 : ℤ) * β)).2
      have harg : P + (-(k : ℤ) - 1 : ℤ) * β + β = P + (-(k : ℤ) : ℤ) * β := by
        push_cast; ring
      rw [harg, ih] at h1
      have hneg := congrArg Neg.neg h1
      rw [neg_neg] at hneg
      rw [← hneg, zpow_sub₀ (by norm_num), zpow_one]
      ring
  have hstep_bi : ∀ (P : ℝ) (k : ℤ), σ (P + (k : ℝ) * β⁻¹) = σ P := by
    intro P k
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih =>
      have harg : P + (((k : ℤ) + 1 : ℤ) : ℝ) * β⁻¹ = (P + ((k : ℤ) : ℝ) * β⁻¹) + β⁻¹ := by
        push_cast; ring
      rw [harg, (hshift _).1, ih]
    | pred k ih =>
      have h1 := (hshift (P + (-(k : ℤ) - 1 : ℤ) * β⁻¹)).1
      have harg : P + (-(k : ℤ) - 1 : ℤ) * β⁻¹ + β⁻¹ = P + (-(k : ℤ) : ℤ) * β⁻¹ := by
        push_cast; ring
      rw [harg, ih] at h1
      exact h1.symm
  have hpos : kacMomentumReal β r s =
      -kacMomentumReal β r s + (m : ℝ) * β + (n : ℝ) * β⁻¹ := by linarith
  have hσ_eq : σ (kacMomentumReal β r s) = (-1 : ℂ) ^ m * σ (kacMomentumReal β r s) := by
    conv_lhs => rw [hpos, add_assoc]
    rw [show -kacMomentumReal β r s + ((m : ℝ) * β + (n : ℝ) * β⁻¹) =
      (-kacMomentumReal β r s + (m : ℝ) * β) + (n : ℝ) * β⁻¹ by ring]
    rw [hstep_bi, hstep_b, heven]
  rcases hm with ⟨t, rfl⟩
  have hpow : (-1 : ℂ) ^ (2 * t + 1) = -1 := by
    rw [zpow_add₀ (by norm_num), zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow,
      one_mul, zpow_one]
  rw [hpow, neg_one_mul] at hσ_eq
  have h2 : (2 : ℂ) * σ (kacMomentumReal β r s) = 0 := by
    calc (2 : ℂ) * σ (kacMomentumReal β r s) =
        σ (kacMomentumReal β r s) - (-σ (kacMomentumReal β r s)) := by ring
      _ = 0 := by rw [← hσ_eq, sub_self]
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- When `p` is odd and `q % 4 = 2`, every `(r, s) ∈ dSeriesDiagIndex p q` has even integer `r`
(explaining the regime where the printed exponent `r / 2` in Eq. (2.29) is an integer). -/
theorem dSeriesDiagIndex_even_r_of_mod_four {p q : ℕ} (hp : Odd p) (hq : q % 4 = 2)
    {r s : ℝ} (hrs : (r, s) ∈ dSeriesDiagIndex p q) : ∃ m : ℤ, r = 2 * m := by
  have hq_even : Even q := ⟨q / 2, by omega⟩
  have hdiag := (Set.ext_iff.mp (dSeriesDiagIndex_eq_of_odd_even hp hq_even) (r, s)).mp hrs
  rcases hdiag with ⟨_, k, hr_eq⟩
  dsimp only at hr_eq
  rcases hp with ⟨j, rfl⟩
  obtain ⟨q₀, rfl⟩ : ∃ q₀, q = 4 * q₀ + 2 := ⟨q / 4, by omega⟩
  refine ⟨k + (2 * j + 1) * q₀ + j + 1, ?_⟩
  rw [hr_eq]
  push_cast; ring

/-- Positive finite-set verification of Eq. (2.29) for `q % 4 = 2`: for any coprime odd `p` and
`q % 4 = 2` (`0 < p`, `0 < q`) with `0 < β` and `β^2 = p / q`, the formula
`σ(P_{\langle r, s\rangle}) = (-1)^{r/2}` is well-defined on the finite diagonal Kac momentum set
`S = {P_{\langle r, s\rangle} | (r, s) ∈ dSeriesDiagIndex p q}` and satisfies `σ(-P) = σ(P)` and
both shift equations (Eq. (2.26)) whenever the shifted momentum remains in `S`. -/
theorem signShift_finite_dSeriesDiag_exists_of_mod_four {p q : ℕ} (hp : Odd p) (hq : q % 4 = 2)
    (hcop : Nat.Coprime p q) (hp0 : 0 < p) (hq0 : 0 < q) {β : ℝ} (hβ : 0 < β)
    (hsq : β ^ 2 = (p : ℝ) / (q : ℝ)) :
    let S : Set ℝ :=
      {P : ℝ | ∃ r s : ℝ, (r, s) ∈ dSeriesDiagIndex p q ∧ P = kacMomentumReal β r s}
    ∃ σ : ℝ → ℂ,
      (∀ r s : ℝ, (r, s) ∈ dSeriesDiagIndex p q →
        ∀ m : ℤ, r = 2 * m → σ (kacMomentumReal β r s) = (-1 : ℂ) ^ m) ∧
      (∀ P ∈ S, σ (-P) = σ P ∧
        (P + β ∈ S → σ (P + β) = -σ P) ∧
        (P + β⁻¹ ∈ S → σ (P + β⁻¹) = σ P)) := by
  classical
  intro S
  have hqR_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq0)
  have hcopZ : IsCoprime (p : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  have hnum : ∀ r s : ℝ,
      2 * β * (q : ℝ) * kacMomentumReal β r s = (p : ℝ) * r - (q : ℝ) * s := by
    intro r s
    rw [kacMomentumReal_def]
    have hmul : 2 * β * (q : ℝ) * ((β * r - s / β) / 2) =
        (q : ℝ) * β ^ 2 * r - (q : ℝ) * s := by
      field_simp [hβ.ne']
    rw [hmul, hsq]
    field_simp [hqR_ne]
  have hs_half : ∀ {r s : ℝ}, (r, s) ∈ dSeriesDiagIndex p q →
      ∃ sz : ℤ, s = (sz : ℝ) + 1 / 2 := by
    intro r s hrs
    rcases hp with ⟨j, rfl⟩
    rcases hrs.1.2.2.2.1 with ⟨l, hl⟩
    dsimp only at hl
    refine ⟨l + j, ?_⟩
    rw [hl]; push_cast; ring
  have hinj_r : ∀ {r₁ s₁ r₂ s₂ : ℝ},
      (r₁, s₁) ∈ dSeriesDiagIndex p q → (r₂, s₂) ∈ dSeriesDiagIndex p q →
      kacMomentumReal β r₁ s₁ = kacMomentumReal β r₂ s₂ → r₁ = r₂ := by
    intro r₁ s₁ r₂ s₂ h₁ h₂ heq
    obtain ⟨m₁, hm₁⟩ := dSeriesDiagIndex_even_r_of_mod_four hp hq h₁
    obtain ⟨m₂, hm₂⟩ := dSeriesDiagIndex_even_r_of_mod_four hp hq h₂
    obtain ⟨sz₁, hsz₁⟩ := hs_half h₁
    obtain ⟨sz₂, hsz₂⟩ := hs_half h₂
    have hlin : (p : ℝ) * r₁ - (q : ℝ) * s₁ = (p : ℝ) * r₂ - (q : ℝ) * s₂ := by
      rw [← hnum, ← hnum, heq]
    have hZ_R : (((p : ℤ) * (2 * (m₁ - m₂)) : ℤ) : ℝ) = (((q : ℤ) * (sz₁ - sz₂) : ℤ) : ℝ) := by
      push_cast; rw [hm₁, hm₂, hsz₁, hsz₂] at hlin; linarith
    have hZ : (p : ℤ) * (2 * (m₁ - m₂)) = (q : ℤ) * (sz₁ - sz₂) := by exact_mod_cast hZ_R
    have hdvd : (q : ℤ) ∣ 2 * (m₁ - m₂) := hcopZ.symm.dvd_of_dvd_mul_left ⟨sz₁ - sz₂, hZ⟩
    rcases hdvd with ⟨k, hk⟩
    have hlt1 : -(q : ℝ) / 2 < r₁ ∧ r₁ < (q : ℝ) / 2 := ⟨h₁.1.2.1, h₁.1.2.2.1⟩
    have hlt2 : -(q : ℝ) / 2 < r₂ ∧ r₂ < (q : ℝ) / 2 := ⟨h₂.1.2.1, h₂.1.2.2.1⟩
    have hbd1 : -(q : ℤ) < 2 * (m₁ - m₂) := by
      exact_mod_cast (by rw [hm₁] at hlt1; rw [hm₂] at hlt2; linarith :
        -(q : ℝ) < 2 * ((m₁ : ℝ) - (m₂ : ℝ)))
    have hbd2 : 2 * (m₁ - m₂) < (q : ℤ) := by
      exact_mod_cast (by rw [hm₁] at hlt1; rw [hm₂] at hlt2; linarith :
        2 * ((m₁ : ℝ) - (m₂ : ℝ)) < (q : ℝ))
    have hk0 : k = 0 := by nlinarith
    rw [hk0, mul_zero] at hk
    have hm_eq : m₁ = m₂ := by omega
    rw [hm₁, hm₂, hm_eq]
  let σ : ℝ → ℂ := fun P ↦
    if h : ∃ r s : ℝ, (r, s) ∈ dSeriesDiagIndex p q ∧ P = kacMomentumReal β r s then
      (-1 : ℂ) ^ (dSeriesDiagIndex_even_r_of_mod_four hp hq h.choose_spec.choose_spec.1).choose
    else 0
  have hσ_eval : ∀ r s : ℝ, (r, s) ∈ dSeriesDiagIndex p q →
      ∀ m : ℤ, r = 2 * m → σ (kacMomentumReal β r s) = (-1 : ℂ) ^ m := by
    intro r s hrs m hm
    have hex : ∃ r' s' : ℝ, (r', s') ∈ dSeriesDiagIndex p q ∧
        kacMomentumReal β r s = kacMomentumReal β r' s' := ⟨r, s, hrs, rfl⟩
    simp only [σ, dite_eq_left hex]
    have hr_eq : hex.choose = r :=
      hinj_r hex.choose_spec.choose_spec.1 hrs hex.choose_spec.choose_spec.2.symm
    have hm_eq : (dSeriesDiagIndex_even_r_of_mod_four hp hq
        hex.choose_spec.choose_spec.1).choose = m := by
      have hspec := (dSeriesDiagIndex_even_r_of_mod_four hp hq
        hex.choose_spec.choose_spec.1).choose_spec
      have h2R : ((2 * m : ℤ) : ℝ) =
          ((2 * (dSeriesDiagIndex_even_r_of_mod_four hp hq
            hex.choose_spec.choose_spec.1).choose : ℤ) : ℝ) := by
        push_cast; linarith [hr_eq, hm, hspec]
      have h2 : (2 : ℤ) * m = 2 * (dSeriesDiagIndex_even_r_of_mod_four hp hq
          hex.choose_spec.choose_spec.1).choose := by exact_mod_cast h2R
      omega
    rw [hm_eq]
  refine ⟨σ, hσ_eval, ?_⟩
  rintro P ⟨r, s, hrs, rfl⟩
  obtain ⟨m, hm⟩ := dSeriesDiagIndex_even_r_of_mod_four hp hq hrs
  obtain ⟨sz, hsz⟩ := hs_half hrs
  have hσP : σ (kacMomentumReal β r s) = (-1 : ℂ) ^ m := hσ_eval r s hrs m hm
  refine ⟨?_, ?_, ?_⟩
  · have hneg_mem : (-r, -s) ∈ dSeriesDiagIndex p q := by
      rcases hrs with ⟨⟨⟨k₁, hk₁⟩, hr1, hr2, ⟨l₁, hl₁⟩, hs1, hs2⟩, ⟨k₂, hk₂⟩⟩
      dsimp only at hk₁ hr1 hr2 hl₁ hs1 hs2 hk₂
      refine ⟨⟨?_, by dsimp only; linarith, by dsimp only; linarith, ?_,
        by dsimp only; linarith, by dsimp only; linarith⟩, ⟨k₂, by dsimp only; linarith⟩⟩
      · obtain ⟨q₀, rfl⟩ : ∃ q₀, q = 2 * q₀ := ⟨q / 2, by omega⟩
        exact ⟨-k₁ - 2 * q₀, by dsimp only; rw [hk₁]; push_cast; ring⟩
      · rcases hp with ⟨j, rfl⟩
        exact ⟨-l₁ - (2 * j + 1), by dsimp only; rw [hl₁]; push_cast; ring⟩
    rw [← kacMomentumReal_neg, hσ_eval (-r) (-s) hneg_mem (-m) (by rw [hm]; push_cast; ring),
      hσP, zpow_neg]
    rcases Int.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · have h1 : (-1 : ℂ) ^ (t + t) = 1 := by
        rw [show t + t = 2 * t by ring, zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num,
          one_zpow]
      rw [h1, inv_one]
    · have h1 : (-1 : ℂ) ^ (2 * t + 1) = -1 := by
        rw [zpow_add₀ (by norm_num), zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow,
          one_mul, zpow_one]
      rw [h1, inv_neg, inv_one]
  · rintro ⟨r', s', hrs', heq⟩
    obtain ⟨m', hm'⟩ := dSeriesDiagIndex_even_r_of_mod_four hp hq hrs'
    obtain ⟨sz', hsz'⟩ := hs_half hrs'
    have hshift : kacMomentumReal β r s + β = kacMomentumReal β (r + 2) s := by
      rw [kacMomentumReal_def, kacMomentumReal_def]; ring
    have hlin : (p : ℝ) * (r + 2) - (q : ℝ) * s = (p : ℝ) * r' - (q : ℝ) * s' := by
      rw [← hnum, ← hnum, ← hshift, heq]
    have hZ_R : (((p : ℤ) * (2 * m + 2 - 2 * m') : ℤ) : ℝ) = (((q : ℤ) * (sz - sz') : ℤ) : ℝ) := by
      push_cast; rw [hm, hm', hsz, hsz'] at hlin; linarith
    have hZ : (p : ℤ) * (2 * m + 2 - 2 * m') = (q : ℤ) * (sz - sz') := by exact_mod_cast hZ_R
    have hdvd : (p : ℤ) ∣ sz - sz' := hcopZ.dvd_of_dvd_mul_left ⟨2 * m + 2 - 2 * m', hZ.symm⟩
    rcases hdvd with ⟨k, hk⟩
    have hlt1 : -(p : ℝ) / 2 < s ∧ s < (p : ℝ) / 2 := ⟨hrs.1.2.2.2.2.1, hrs.1.2.2.2.2.2⟩
    have hlt2 : -(p : ℝ) / 2 < s' ∧ s' < (p : ℝ) / 2 := ⟨hrs'.1.2.2.2.2.1, hrs'.1.2.2.2.2.2⟩
    have hbd1 : -(p : ℤ) < sz - sz' := by
      exact_mod_cast (by rw [hsz] at hlt1; rw [hsz'] at hlt2; linarith :
        -(p : ℝ) < (sz : ℝ) - (sz' : ℝ))
    have hbd2 : sz - sz' < (p : ℤ) := by
      exact_mod_cast (by rw [hsz] at hlt1; rw [hsz'] at hlt2; linarith :
        (sz : ℝ) - (sz' : ℝ) < (p : ℝ))
    have hk0 : k = 0 := by nlinarith
    rw [hk0, mul_zero] at hk
    have hsz_eq : sz = sz' := by omega
    have hmul0 : (p : ℤ) * (2 * m + 2 - 2 * m') = 0 := by rw [hZ, hsz_eq, sub_self, mul_zero]
    have hm'_eq : m' = m + 1 := by
      have h2 := (mul_eq_zero.mp hmul0).resolve_left (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hp0))
      omega
    rw [heq, hσ_eval r' s' hrs' m' hm', hm'_eq, hσP, zpow_add₀ (by norm_num), zpow_one]; ring
  · rintro ⟨r', s', hrs', heq⟩
    obtain ⟨m', hm'⟩ := dSeriesDiagIndex_even_r_of_mod_four hp hq hrs'
    obtain ⟨sz', hsz'⟩ := hs_half hrs'
    have hshift : kacMomentumReal β r s + β⁻¹ = kacMomentumReal β r (s - 2) := by
      rw [kacMomentumReal_def, kacMomentumReal_def, div_eq_mul_inv]; ring
    have hlin : (p : ℝ) * r - (q : ℝ) * (s - 2) = (p : ℝ) * r' - (q : ℝ) * s' := by
      rw [← hnum, ← hnum, ← hshift, heq]
    have hZ_R : (((p : ℤ) * (2 * (m - m')) : ℤ) : ℝ) = (((q : ℤ) * (sz - 2 - sz') : ℤ) : ℝ) := by
      push_cast; rw [hm, hm', hsz, hsz'] at hlin; linarith
    have hZ : (p : ℤ) * (2 * (m - m')) = (q : ℤ) * (sz - 2 - sz') := by exact_mod_cast hZ_R
    have hdvd : (q : ℤ) ∣ 2 * (m - m') := hcopZ.symm.dvd_of_dvd_mul_left ⟨sz - 2 - sz', hZ⟩
    rcases hdvd with ⟨k, hk⟩
    have hlt1 : -(q : ℝ) / 2 < r ∧ r < (q : ℝ) / 2 := ⟨hrs.1.2.1, hrs.1.2.2.1⟩
    have hlt2 : -(q : ℝ) / 2 < r' ∧ r' < (q : ℝ) / 2 := ⟨hrs'.1.2.1, hrs'.1.2.2.1⟩
    have hbd1 : -(q : ℤ) < 2 * (m - m') := by
      exact_mod_cast (by rw [hm] at hlt1; rw [hm'] at hlt2; linarith :
        -(q : ℝ) < 2 * ((m : ℝ) - (m' : ℝ)))
    have hbd2 : 2 * (m - m') < (q : ℤ) := by
      exact_mod_cast (by rw [hm] at hlt1; rw [hm'] at hlt2; linarith :
        2 * ((m : ℝ) - (m' : ℝ)) < (q : ℝ))
    have hk0 : k = 0 := by nlinarith
    rw [hk0, mul_zero] at hk
    have hm'_eq : m' = m := by omega
    rw [heq, hσ_eval r' s' hrs' m' hm', hm'_eq, hσP]

/-- Finite-set counterexample for Eq. (2.29) (`arXiv:1909.10784v4`) at the
Ising D-series minimal model `(p, q) = (3, 4)` (`q % 4 = 0`): every `(r, s) ∈ dSeriesDiagIndex 3 4`
has odd `r`, while `P_{\langle -1, -1/2\rangle} = -P_{\langle 1, 1/2\rangle}` and
`P_{\langle -1, -1/2\rangle} + β = P_{\langle 1, -1/2\rangle}` force any `σ` satisfying
`σ(-P) = σ(P)` and `σ(P + β) = -σ(P)` on the 4-point diagonal Kac set alone to satisfy
`σ(P_{\langle 1, -1/2\rangle}) = -σ(P_{\langle 1, 1/2\rangle})`, distinguishing this parity regime
from any formula such as `(-1)^{r/2}` depending only on `r`. -/
theorem erratum_eq_sdmm_finite_counterexample :
    let β : ℝ := Real.sqrt (3 / 4)
    let S : Set ℝ := {P : ℝ | ∃ r s : ℝ, (r, s) ∈ dSeriesDiagIndex 3 4 ∧ P = kacMomentumReal β r s}
    Odd 3 ∧ Even 4 ∧ Nat.Coprime 3 4 ∧ 2 ≤ 3 ∧ 2 ≤ 4 ∧ 0 < β ∧ β ^ 2 = (3 : ℝ) / 4 ∧
      ((1 : ℝ), (1 / 2 : ℝ)) ∈ dSeriesDiagIndex 3 4 ∧
      ((1 : ℝ), (-1 / 2 : ℝ)) ∈ dSeriesDiagIndex 3 4 ∧
      ((-1 : ℝ), (-1 / 2 : ℝ)) ∈ dSeriesDiagIndex 3 4 ∧
      (∀ r s : ℝ, (r, s) ∈ dSeriesDiagIndex 3 4 → ∃ m : ℤ, r = 2 * m + 1) ∧
      (∀ σ : ℝ → ℂ,
        (∀ P ∈ S, σ (-P) = σ P ∧ (P + β ∈ S → σ (P + β) = -σ P)) →
        σ (kacMomentumReal β 1 (-1 / 2)) = -σ (kacMomentumReal β 1 (1 / 2))) := by
  intro β S
  have hβ : 0 < β := Real.sqrt_pos.mpr (by norm_num)
  have hsq : β ^ 2 = (3 : ℝ) / 4 := Real.sq_sqrt (by norm_num)
  have h1p : ((1 : ℝ), (1 / 2 : ℝ)) ∈ dSeriesDiagIndex 3 4 := mem_dSeriesDiagIndex_three_four
  have h1m : ((1 : ℝ), (-1 / 2 : ℝ)) ∈ dSeriesDiagIndex 3 4 :=
    ⟨⟨⟨-1, by norm_num⟩, by norm_num, by norm_num, ⟨-2, by norm_num⟩, by norm_num, by norm_num⟩,
      ⟨-4, by norm_num⟩⟩
  have hm1m : ((-1 : ℝ), (-1 / 2 : ℝ)) ∈ dSeriesDiagIndex 3 4 :=
    ⟨⟨⟨-3, by norm_num⟩, by norm_num, by norm_num, ⟨-2, by norm_num⟩, by norm_num, by norm_num⟩,
      ⟨-3, by norm_num⟩⟩
  have hodd : ∀ r s : ℝ, (r, s) ∈ dSeriesDiagIndex 3 4 → ∃ m : ℤ, r = 2 * m + 1 := by
    intro r s hrs
    have hdiag := (Set.ext_iff.mp
      (dSeriesDiagIndex_eq_of_odd_even (by decide : Odd 3) (by decide : Even 4)) (r, s)).mp hrs
    rcases hdiag with ⟨_, k, hr_eq⟩
    dsimp only at hr_eq
    exact ⟨k + 3, by rw [hr_eq]; push_cast; ring⟩
  refine ⟨by decide, by decide, by decide, by decide, by decide, hβ, hsq,
    h1p, h1m, hm1m, hodd, fun σ hσ ↦ ?_⟩
  have hm_mem : kacMomentumReal β (-1) (-1 / 2) ∈ S := ⟨-1, -1 / 2, hm1m, rfl⟩
  have hp_mem : kacMomentumReal β 1 (-1 / 2) ∈ S := ⟨1, -1 / 2, h1m, rfl⟩
  have hadd : kacMomentumReal β (-1) (-1 / 2) + β = kacMomentumReal β 1 (-1 / 2) := by
    rw [kacMomentumReal_def, kacMomentumReal_def]; ring
  have hneg : -kacMomentumReal β (-1) (-1 / 2) = kacMomentumReal β 1 (1 / 2) := by
    rw [kacMomentumReal_def, kacMomentumReal_def]; ring
  have hrel := hσ (kacMomentumReal β (-1) (-1 / 2)) hm_mem
  have hshift := hrel.2 (by rwa [hadd])
  rw [hadd] at hshift
  rw [hshift, hrel.1.symm, hneg]

end Papers.arxiv_1909_10784

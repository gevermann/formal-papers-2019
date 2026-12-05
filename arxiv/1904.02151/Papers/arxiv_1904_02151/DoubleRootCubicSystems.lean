module

public import Papers.arxiv_1904_02151.Defs
public import PaperLib.Analysis.Polynomial.RootEvolution
public import PaperLib.Analysis.SpecialFunctions.JacobiElliptic.AnharmonicOscillator
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Calogero, Farrin Payandeh,
   "Solvable Dynamical Systems in the Plane with Polynomial Interactions", arXiv:1904.02151
   (v1), https://arxiv.org/abs/1904.02151. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

/-!
# Double-Root Cubic Preamble and Example 2 (`arXiv:1904.02151v1`, Section 3 & Subsection 3.1)

Formalization of the Section 3 preamble (Eqs. 25–31) and Subsection 3.1 (Example 2) of Calogero
and Payandeh, *Solvable Dynamical Systems in the Plane with Polynomial Interactions*
(`arXiv:1904.02151v1`). The Section 3 preamble recalls `doubleRootCubic_factorization`,
`doubleRootCubic_vieta_vanishing`, `doubleRootCubic_pairOneTwo`,
`doubleRootCubic_pairOneTwo_converse`, `doubleRootCubic_pairOneThree`,
`doubleRootCubic_pairOneThree_converse`, `doubleRootCubic_pairTwoThree`, and
`doubleRootCubic_pairTwoThree_converse` from `PaperLib.Analysis.Polynomial.RootEvolution`, and
Subsection 3.1 derives Example 2 reductions and Jacobi elliptic solutions using
`PaperLib.Analysis.SpecialFunctions.JacobiElliptic.AnharmonicOscillator`.
-/

public section

noncomputable section

namespace Papers.arxiv_1904_02151

open Complex Filter Set Topology
open scoped Real Polynomial

private lemma hasDerivAt_fin2_iff {x : ℝ → Fin 2 → ℂ} {v : Fin 2 → ℂ} {t : ℝ} :
    HasDerivAt x v t ↔
      HasDerivAt (fun τ ↦ x τ 0) (v 0) t ∧ HasDerivAt (fun τ ↦ x τ 1) (v 1) t := by
  rw [hasDerivAt_pi, Fin.forall_fin_two]

private lemma eval_aeval_fin2 {R : Type*} [CommRing R]
    (p₁ p₂ : MvPolynomial (Fin 2) R) (v : Fin 2 → R) (f : MvPolynomial (Fin 2) R) :
    MvPolynomial.eval v (MvPolynomial.aeval ![p₁, p₂] f) =
      MvPolynomial.eval ![MvPolynomial.eval v p₁, MvPolynomial.eval v p₂] f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add u w hu hw => simp only [map_add] at *; rw [hu, hw]
  | mul_X u i hu => fin_cases i <;> simp [hu]

/-! ### Section 3 Preamble: Double-Root Cubic Relations (Eqs. 25–31) -/

/-- Vieta factorization of a monic cubic with double root `x₁`
(`main.tex` Eq. 25, `\label{p3zt}`). -/
theorem doubleRootCubic_factorization {R : Type*} [CommRing R] (x₁ x₂ : R) :
    (Polynomial.X - Polynomial.C x₁) ^ 2 * (Polynomial.X - Polynomial.C x₂) =
      Polynomial.X ^ 3 + Polynomial.C (-(2 * x₁ + x₂)) * Polynomial.X ^ 2 +
        Polynomial.C (x₁ * (x₁ + 2 * x₂)) * Polynomial.X + Polynomial.C (-x₁ ^ 2 * x₂) :=
  Polynomial.doubleRootCubic_eq x₁ x₂

/-- Algebraic Vieta and double-root vanishing identities (`main.tex` Eqs. 26–28). -/
theorem doubleRootCubic_vieta_vanishing {R : Type*} [CommRing R] {x₁ x₂ y₁ y₂ y₃ : R}
    (h₁ : y₁ = -(2 * x₁ + x₂)) (h₂ : y₂ = x₁ * (x₁ + 2 * x₂)) (h₃ : y₃ = -x₁ ^ 2 * x₂) :
    x₁ ^ 3 + y₁ * x₁ ^ 2 + y₂ * x₁ + y₃ = 0 ∧ 3 * x₁ ^ 2 + 2 * y₁ * x₁ + y₂ = 0 ∧
      2 * x₁ ^ 3 + y₁ * x₁ ^ 2 - y₃ = 0 ∧ x₁ ^ 3 - y₂ * x₁ - 2 * y₃ = 0 :=
  Polynomial.doubleRootCubic_vieta_relations h₁ h₂ h₃

/-- Forward differential identity for `(y₁, y₂)` (`main.tex` Eq. 29, `\label{x12dotEx2}`). -/
theorem doubleRootCubic_pairOneTwo {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {𝔽 : Type*} [NormedField 𝔽] [NormedAlgebra 𝕜 𝔽] [NeZero (2 : 𝔽)]
    {x₁ x₂ y₁ y₂ : 𝕜 → 𝔽} {y₁' y₂' : 𝔽} {t : 𝕜}
    (hx₁ : DifferentiableAt 𝕜 x₁ t) (hx₂ : DifferentiableAt 𝕜 x₂ t)
    (hy₁ : HasDerivAt y₁ y₁' t) (hy₂ : HasDerivAt y₂ y₂' t)
    (h₁ : ∀ᶠ s in 𝓝 t, y₁ s = -(2 * x₁ s + x₂ s))
    (h₂ : ∀ᶠ s in 𝓝 t, y₂ s = x₁ s * (x₁ s + 2 * x₂ s)) (hne : x₁ t ≠ x₂ t) :
    HasDerivAt x₁ (-(2 * x₁ t * y₁' + y₂') / (2 * (x₁ t - x₂ t))) t ∧
      HasDerivAt x₂ (((x₁ t + x₂ t) * y₁' + y₂') / (x₁ t - x₂ t)) t :=
  Polynomial.doubleRootCubic_hasDerivAt_of_pairOneTwo hx₁ hx₂ hy₁ hy₂ h₁ h₂ hne

/-- Converse differential identity for `(y₁, y₂)` (`main.tex` Eq. 29, `\label{x12dotEx2}`). -/
theorem doubleRootCubic_pairOneTwo_converse {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {𝔽 : Type*} [NormedField 𝔽] [NormedAlgebra 𝕜 𝔽] [NeZero (2 : 𝔽)]
    {x₁ x₂ y₁ y₂ : 𝕜 → 𝔽} {y₁' y₂' : 𝔽} {t : 𝕜}
    (hx₁ : DifferentiableAt 𝕜 x₁ t) (hy₁ : HasDerivAt y₁ y₁' t) (hy₂ : HasDerivAt y₂ y₂' t)
    (hroot : ∀ᶠ s in 𝓝 t, 3 * x₁ s ^ 2 + 2 * y₁ s * x₁ s + y₂ s = 0)
    (hx₂ : ∀ᶠ s in 𝓝 t, x₂ s = -y₁ s - 2 * x₁ s) (hne : x₁ t ≠ x₂ t) :
    (∀ᶠ s in 𝓝 t, y₂ s = x₁ s * (x₁ s + 2 * x₂ s)) ∧
      HasDerivAt x₁ (-(2 * x₁ t * y₁' + y₂') / (2 * (x₁ t - x₂ t))) t ∧
      HasDerivAt x₂ (((x₁ t + x₂ t) * y₁' + y₂') / (x₁ t - x₂ t)) t :=
  Polynomial.doubleRootCubic_hasDerivAt_of_pairOneTwo_converse hx₁ hy₁ hy₂ hroot hx₂ hne

/-- Forward differential identity for `(y₁, y₃)` (`main.tex` Eq. 30, `\label{x12dotEx3}`). -/
theorem doubleRootCubic_pairOneThree {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {𝔽 : Type*} [NormedField 𝔽] [NormedAlgebra 𝕜 𝔽] [NeZero (2 : 𝔽)]
    {x₁ x₂ y₁ y₃ : 𝕜 → 𝔽} {y₁' y₃' : 𝔽} {t : 𝕜}
    (hx₁ : DifferentiableAt 𝕜 x₁ t) (hx₂ : DifferentiableAt 𝕜 x₂ t)
    (hy₁ : HasDerivAt y₁ y₁' t) (hy₃ : HasDerivAt y₃ y₃' t)
    (h₁ : ∀ᶠ s in 𝓝 t, y₁ s = -(2 * x₁ s + x₂ s))
    (h₃ : ∀ᶠ s in 𝓝 t, y₃ s = -x₁ s ^ 2 * x₂ s) (hx₁0 : x₁ t ≠ 0) (hne : x₁ t ≠ x₂ t) :
    HasDerivAt x₁ (-(x₁ t ^ 2 * y₁' - y₃') / (2 * x₁ t * (x₁ t - x₂ t))) t ∧
      HasDerivAt x₂ ((x₁ t * x₂ t * y₁' - y₃') / (x₁ t * (x₁ t - x₂ t))) t :=
  Polynomial.doubleRootCubic_hasDerivAt_of_pairOneThree hx₁ hx₂ hy₁ hy₃ h₁ h₃ hx₁0 hne

/-- Converse differential identity for `(y₁, y₃)` (`main.tex` Eq. 30, `\label{x12dotEx3}`). -/
theorem doubleRootCubic_pairOneThree_converse {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {𝔽 : Type*} [NormedField 𝔽] [NormedAlgebra 𝕜 𝔽] [NeZero (2 : 𝔽)]
    {x₁ x₂ y₁ y₃ : 𝕜 → 𝔽} {y₁' y₃' : 𝔽} {t : 𝕜}
    (hx₁ : DifferentiableAt 𝕜 x₁ t) (hy₁ : HasDerivAt y₁ y₁' t) (hy₃ : HasDerivAt y₃ y₃' t)
    (hroot : ∀ᶠ s in 𝓝 t, 2 * x₁ s ^ 3 + y₁ s * x₁ s ^ 2 - y₃ s = 0)
    (hx₂ : ∀ᶠ s in 𝓝 t, x₂ s = -y₁ s - 2 * x₁ s) (hx₁0 : x₁ t ≠ 0) (hne : x₁ t ≠ x₂ t) :
    (∀ᶠ s in 𝓝 t, y₃ s = -x₁ s ^ 2 * x₂ s) ∧
      HasDerivAt x₁ (-(x₁ t ^ 2 * y₁' - y₃') / (2 * x₁ t * (x₁ t - x₂ t))) t ∧
      HasDerivAt x₂ ((x₁ t * x₂ t * y₁' - y₃') / (x₁ t * (x₁ t - x₂ t))) t :=
  Polynomial.doubleRootCubic_hasDerivAt_of_pairOneThree_converse
    hx₁ hy₁ hy₃ hroot hx₂ hx₁0 hne

/-- Forward differential identity for `(y₂, y₃)` (`main.tex` Eq. 31, `\label{x12dotEx4}`). -/
theorem doubleRootCubic_pairTwoThree {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {𝔽 : Type*} [NormedField 𝔽] [NormedAlgebra 𝕜 𝔽] [NeZero (2 : 𝔽)]
    {x₁ x₂ y₂ y₃ : 𝕜 → 𝔽} {y₂' y₃' : 𝔽} {t : 𝕜}
    (hx₁ : DifferentiableAt 𝕜 x₁ t) (hx₂ : DifferentiableAt 𝕜 x₂ t)
    (hy₂ : HasDerivAt y₂ y₂' t) (hy₃ : HasDerivAt y₃ y₃' t)
    (h₂ : ∀ᶠ s in 𝓝 t, y₂ s = x₁ s * (x₁ s + 2 * x₂ s))
    (h₃ : ∀ᶠ s in 𝓝 t, y₃ s = -x₁ s ^ 2 * x₂ s) (hx₁0 : x₁ t ≠ 0) (hne : x₁ t ≠ x₂ t) :
    HasDerivAt x₁ ((x₁ t * y₂' + 2 * y₃') / (2 * x₁ t * (x₁ t - x₂ t))) t ∧
      HasDerivAt x₂ (-(x₁ t * x₂ t * y₂' + (x₁ t + x₂ t) * y₃') /
        (x₁ t ^ 2 * (x₁ t - x₂ t))) t :=
  Polynomial.doubleRootCubic_hasDerivAt_of_pairTwoThree hx₁ hx₂ hy₂ hy₃ h₂ h₃ hx₁0 hne

/-- Converse differential identity for `(y₂, y₃)` (`main.tex` Eq. 31, `\label{x12dotEx4}`). -/
theorem doubleRootCubic_pairTwoThree_converse {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {𝔽 : Type*} [NormedField 𝔽] [NormedAlgebra 𝕜 𝔽] [NeZero (2 : 𝔽)]
    {x₁ x₂ y₂ y₃ : 𝕜 → 𝔽} {y₂' y₃' : 𝔽} {t : 𝕜}
    (hx₁ : DifferentiableAt 𝕜 x₁ t) (hy₂ : HasDerivAt y₂ y₂' t) (hy₃ : HasDerivAt y₃ y₃' t)
    (hroot : ∀ᶠ s in 𝓝 t, x₁ s ^ 3 - y₂ s * x₁ s - 2 * y₃ s = 0)
    (hx₂ : ∀ᶠ s in 𝓝 t, x₂ s = -y₃ s / x₁ s ^ 2) (hx₁0 : x₁ t ≠ 0) (hne : x₁ t ≠ x₂ t) :
    (∀ᶠ s in 𝓝 t, y₂ s = x₁ s * (x₁ s + 2 * x₂ s) ∧ y₃ s = -x₁ s ^ 2 * x₂ s) ∧
      HasDerivAt x₁ ((x₁ t * y₂' + 2 * y₃') / (2 * x₁ t * (x₁ t - x₂ t))) t ∧
      HasDerivAt x₂ (-(x₁ t * x₂ t * y₂' + (x₁ t + x₂ t) * y₃') /
        (x₁ t ^ 2 * (x₁ t - x₂ t))) t :=
  Polynomial.doubleRootCubic_hasDerivAt_of_pairTwoThree_converse
    hx₁ hy₂ hy₃ hroot hx₂ hx₁0 hne

/-! ### Subsection 3.1: Example 2 (`main.tex` lines 507–590) -/

/-- Polynomiality sufficiency of `main.tex` Eq. (33) (`\label{Cond2}`). -/
theorem cond2_dvd_numerators {R : Type*} [CommRing R] [IsDomain R] [Infinite R]
    (f₁ f₂ : MvPolynomial (Fin 2) R)
    (hcond : ∀ x : R,
      2 * x * MvPolynomial.eval ![-3 * x, 3 * x ^ 2] f₁ +
        MvPolynomial.eval ![-3 * x, 3 * x ^ 2] f₂ = 0) :
    let p₁ : MvPolynomial (Fin 2) R := -(2 * MvPolynomial.X 0 + MvPolynomial.X 1)
    let p₂ : MvPolynomial (Fin 2) R := MvPolynomial.X 0 * (MvPolynomial.X 0 + 2 * MvPolynomial.X 1)
    let g₁ := MvPolynomial.aeval ![p₁, p₂] f₁
    let g₂ := MvPolynomial.aeval ![p₁, p₂] f₂
    MvPolynomial.X 0 - MvPolynomial.X 1 ∣ 2 * MvPolynomial.X 0 * g₁ + g₂ ∧
      MvPolynomial.X 0 - MvPolynomial.X 1 ∣ (MvPolynomial.X 0 + MvPolynomial.X 1) * g₁ + g₂ := by
  intro p₁ p₂ g₁ g₂
  have hev : ∀ (x : R) (f : MvPolynomial (Fin 2) R),
      MvPolynomial.eval (fun _ : Fin 2 ↦ x) (MvPolynomial.aeval ![p₁, p₂] f) =
        MvPolynomial.eval ![-3 * x, 3 * x ^ 2] f := fun x f ↦ by
    have hv : ![MvPolynomial.eval (fun _ : Fin 2 ↦ x) p₁,
        MvPolynomial.eval (fun _ : Fin 2 ↦ x) p₂] = ![-3 * x, 3 * x ^ 2] := by
      ext i; fin_cases i <;> simp [p₁, p₂] <;> ring
    rw [eval_aeval_fin2, hv]
  refine ⟨Polynomial.X_sub_Y_dvd_of_diag_eq_zero _ fun x ↦
      by simpa [g₁, g₂, hev] using hcond x,
    Polynomial.X_sub_Y_dvd_of_diag_eq_zero _ fun x ↦ ?_⟩
  simp only [map_add, map_mul, MvPolynomial.eval_X, g₁, g₂, hev]; linear_combination hcond x

/-- Polynomial right-hand side representation for Eq. (`\label{Ex2b}`)
under Eq. (`\label{Cond2}`). -/
theorem cond2_exists_poly_rhs {R : Type*} [Field R] [Infinite R] [NeZero (2 : R)]
    (f₁ f₂ : MvPolynomial (Fin 2) R)
    (hcond : ∀ x : R,
      2 * x * MvPolynomial.eval ![-3 * x, 3 * x ^ 2] f₁ +
        MvPolynomial.eval ![-3 * x, 3 * x ^ 2] f₂ = 0) :
    ∃ P : Fin 2 → MvPolynomial (Fin 2) R, ∀ {x₁ x₂ : R}, x₁ ≠ x₂ →
      -(2 * x₁ * MvPolynomial.eval ![-(2 * x₁ + x₂), x₁ * (x₁ + 2 * x₂)] f₁ +
          MvPolynomial.eval ![-(2 * x₁ + x₂), x₁ * (x₁ + 2 * x₂)] f₂) / (2 * (x₁ - x₂)) =
        MvPolynomial.eval ![x₁, x₂] (P 0) ∧
      ((x₁ + x₂) * MvPolynomial.eval ![-(2 * x₁ + x₂), x₁ * (x₁ + 2 * x₂)] f₁ +
          MvPolynomial.eval ![-(2 * x₁ + x₂), x₁ * (x₁ + 2 * x₂)] f₂) / (x₁ - x₂) =
        MvPolynomial.eval ![x₁, x₂] (P 1) := by
  obtain ⟨⟨Q₁, hQ₁⟩, ⟨Q₂, hQ₂⟩⟩ := cond2_dvd_numerators f₁ f₂ hcond
  refine ⟨![-MvPolynomial.C (2⁻¹ : R) * Q₁, Q₂], fun {x₁ x₂} hne ↦ ?_⟩
  have hsub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hne
  have h2 : (2 : R) ≠ 0 := NeZero.ne 2
  have hev₁ := congrArg (MvPolynomial.eval ![x₁, x₂]) hQ₁
  have hev₂ := congrArg (MvPolynomial.eval ![x₁, x₂]) hQ₂
  simp only [map_add, map_mul, map_sub, map_ofNat, MvPolynomial.eval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, eval_aeval_fin2, map_neg] at hev₁ hev₂
  refine ⟨?_, ?_⟩
  · rw [hev₁]; simp only [Matrix.cons_val_zero, map_mul, map_neg, MvPolynomial.eval_C]
    field_simp [h2, hsub]
  · rw [hev₂]; simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]; field_simp [hsub]

/-- Parameter condition (`\label{alphabeta2}`, `main.tex` Eq. 34) for `auxAnharmonicVec`. -/
theorem example2_param_condition_iff (α₀ α₁ β₀ β₁ : ℂ) :
    (∀ x : ℂ, 2 * x * auxAnharmonicVec α₀ α₁ β₀ β₁ ![-3 * x, 3 * x ^ 2] 0 +
        auxAnharmonicVec α₀ α₁ β₀ β₁ ![-3 * x, 3 * x ^ 2] 1 = 0) ↔
      α₀ = 3 * β₀ / 2 ∧ α₁ = 9 * β₁ / 2 := by
  constructor
  · intro h; have h1 := h 1; have h2 := h 2
    simp only [auxAnharmonicVec_zero, auxAnharmonicVec_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1 h2
    exact ⟨by linear_combination (8 * h1 - h2) / 12, by linear_combination (h2 - 2 * h1) / 36⟩
  · rintro ⟨rfl, rfl⟩ x
    simp only [auxAnharmonicVec_zero, auxAnharmonicVec_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring

/-- Forward ODE reduction for **Example 2** (`\label{Ex21}` with `a = -β₀ / 2`, `b = -β₁ / 2`). -/
theorem example2_to_auxAnharmonic {β₀ β₁ : ℂ} {x : ℝ → Fin 2 → ℂ} {s : Set ℝ}
    (hx : IsExample2SolOn (-β₀ / 2) (-β₁ / 2) x s) :
    IsAuxAnharmonicSolOn (3 * β₀ / 2) (9 * β₁ / 2) β₀ β₁
      (fun t ↦ ![-(2 * x t 0 + x t 1), x t 0 * (x t 0 + 2 * x t 1)]) s := by
  intro t ht
  have hxt := (hasDerivAt_pi).mp (hx t ht)
  have hx₀ := hxt 0; have hx₁ := hxt 1
  simp only [example2Vec_zero, example2Vec_one] at hx₀ hx₁
  rw [hasDerivAt_fin2_iff]
  simp only [auxAnharmonicVec_zero, auxAnharmonicVec_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  refine ⟨((hx₀.const_mul 2).add hx₁).neg.congr_deriv (by ring),
    (hx₀.mul (hx₀.add (hx₁.const_mul 2))).congr_deriv (by simp only [Pi.add_apply]; ring)⟩

/-- Backward ODE reconstruction for **Example 2** (`main.tex` lines 575–590). -/
theorem auxAnharmonic_to_example2 {β₀ β₁ : ℂ} {y x : ℝ → Fin 2 → ℂ} {s : Set ℝ}
    (hs : IsOpen s) (hy : IsAuxAnharmonicSolOn (3 * β₀ / 2) (9 * β₁ / 2) β₀ β₁ y s)
    (hx₀ : ∀ t ∈ s, DifferentiableAt ℝ (fun τ ↦ x τ 0) t)
    (hroot : ∀ t ∈ s, 3 * x t 0 ^ 2 + 2 * y t 0 * x t 0 + y t 1 = 0)
    (hx₁ : ∀ t ∈ s, x t 1 = -y t 0 - 2 * x t 0) (hne : ∀ t ∈ s, x t 0 ≠ x t 1) :
    IsExample2SolOn (-β₀ / 2) (-β₁ / 2) x s := by
  intro t ht
  have hyt := (hasDerivAt_pi).mp (hy t ht)
  have hy₀ := hyt 0; have hy₁ := hyt 1
  simp only [auxAnharmonicVec_zero, auxAnharmonicVec_one] at hy₀ hy₁
  obtain ⟨hy₂_ev, hdx₀, hdx₁⟩ := doubleRootCubic_pairOneTwo_converse (hx₀ t ht) hy₀ hy₁
    (Filter.eventually_of_mem (hs.mem_nhds ht) hroot)
    (Filter.eventually_of_mem (hs.mem_nhds ht) hx₁) (hne t ht)
  have hy₂_t : y t 1 = x t 0 * (x t 0 + 2 * x t 1) := hy₂_ev.self_of_nhds
  have hy₁_t : y t 0 = -(2 * x t 0 + x t 1) := by linear_combination hx₁ t ht
  have hsub : x t 0 - x t 1 ≠ 0 := sub_ne_zero.mpr (hne t ht)
  rw [hasDerivAt_fin2_iff]
  simp only [example2Vec_zero, example2Vec_one]
  refine ⟨hdx₀.congr_deriv (by rw [hy₁_t, hy₂_t]; field_simp [hsub]; ring),
    hdx₁.congr_deriv (by rw [hy₁_t, hy₂_t]; field_simp [hsub]; ring)⟩

/-- Explicit Jacobi elliptic `sn` solution of
`IsAuxAnharmonicSolOn (3 * β₀ / 2) (9 * β₁ / 2) β₀ β₁` on the analyticity strip. -/
theorem example2_auxAnharmonic_sn_sol {k : ℝ} (hk : k ^ 2 < 1) {β₀ β₁ lam μ ρ : ℂ}
    (hβ₁ : β₁ ≠ 0)
    (hlam : lam ^ 2 = -8 * (3 * β₀ / 4) * (3 * β₁ / 4) / (1 + (k : ℂ) ^ 2))
    (hμ : μ ^ 2 = -2 * (3 * β₀ / 4) * (k : ℂ) ^ 2 / ((3 * β₁ / 4) * (1 + (k : ℂ) ^ 2))) :
    IsAuxAnharmonicSolOn (3 * β₀ / 2) (9 * β₁ / 2) β₀ β₁
      (fun t ↦ ![JacobiElliptic.anharmonicSnSol k lam μ ρ t,
        2 * (μ * lam * JacobiElliptic.complexJacobiCn k (lam * (t : ℂ) + ρ) *
          JacobiElliptic.complexJacobiDn k (lam * (t : ℂ) + ρ) - 3 * β₀ / 2) / (9 * β₁)])
      {t : ℝ | |(lam * (t : ℂ) + ρ).im| <
        TauCeti.Real.legendreK (JacobiElliptic.complementaryModulus k)} := by
  let s : Set ℝ := {t : ℝ | |(lam * (t : ℂ) + ρ).im| <
    TauCeti.Real.legendreK (JacobiElliptic.complementaryModulus k)}
  have hs_open : IsOpen s := by
    have hcont : Continuous fun t : ℝ ↦ (lam * (t : ℂ) + ρ).im :=
      Complex.continuous_im.comp
        ((continuous_const.mul Complex.continuous_ofReal).add continuous_const)
    rw [show s = (fun t : ℝ ↦ (lam * (t : ℂ) + ρ).im) ⁻¹'
        Ioo (-TauCeti.Real.legendreK (JacobiElliptic.complementaryModulus k))
          (TauCeti.Real.legendreK (JacobiElliptic.complementaryModulus k)) by
        ext t; simp [s, abs_lt]]
    exact isOpen_Ioo.preimage hcont
  have hB₁ : (3 * β₁ / 4 : ℂ) ≠ 0 := fun h ↦ hβ₁ (by linear_combination 4 * h / 3)
  intro t ht
  have ht' : |(lam * (t : ℂ) + ρ).im| <
      TauCeti.Real.legendreK (JacobiElliptic.complementaryModulus k) := ht
  have hsn := JacobiElliptic.hasDerivAt_anharmonicSnSol hk (μ := μ) ht'
  have hsn2 := JacobiElliptic.hasDerivAt_deriv_anharmonicSnSol hk hB₁ hlam hμ ht'
  have hev : deriv (JacobiElliptic.anharmonicSnSol k lam μ ρ) =ᶠ[𝓝 t]
      (fun τ : ℝ ↦ μ * lam * JacobiElliptic.complexJacobiCn k (lam * (τ : ℂ) + ρ) *
        JacobiElliptic.complexJacobiDn k (lam * (τ : ℂ) + ρ)) :=
    Filter.eventually_of_mem (hs_open.mem_nhds ht)
      fun τ hτ ↦ (JacobiElliptic.hasDerivAt_anharmonicSnSol hk hτ).deriv
  have hcd := hsn2.congr_of_eventuallyEq hev.symm
  rw [hasDerivAt_fin2_iff]
  simp only [auxAnharmonicVec_zero, auxAnharmonicVec_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  refine ⟨hsn.congr_deriv (by field_simp [hβ₁]; ring),
    (((hcd.sub_const (3 * β₀ / 2)).const_mul 2).div_const (9 * β₁)).congr_deriv
      (by field_simp [hβ₁]; ring)⟩

/-- Global real Jacobi elliptic `sn` solution of
`IsAuxAnharmonicSolOn (3 * β₀ / 2) (9 * β₁ / 2) β₀ β₁` on `ℝ`. -/
theorem example2_auxAnharmonic_real_sn_sol {k β₀ β₁ lam μ ρ : ℝ} (hk : k ^ 2 < 1)
    (hβ₁ : β₁ ≠ 0)
    (hlam : lam ^ 2 = -8 * (3 * β₀ / 4) * (3 * β₁ / 4) / (1 + k ^ 2))
    (hμ : μ ^ 2 = -2 * (3 * β₀ / 4) * k ^ 2 / ((3 * β₁ / 4) * (1 + k ^ 2))) :
    IsAuxAnharmonicSolOn (3 * (β₀ : ℂ) / 2) (9 * (β₁ : ℂ) / 2) β₀ β₁
      (fun t ↦ ![((JacobiElliptic.realAnharmonicSnSol k lam μ ρ t : ℝ) : ℂ),
        2 * (((deriv (JacobiElliptic.realAnharmonicSnSol k lam μ ρ) t : ℝ) : ℂ) -
          3 * (β₀ : ℂ) / 2) / (9 * (β₁ : ℂ))]) Set.univ := by
  have hB₁ : 3 * β₁ / 4 ≠ 0 := by positivity
  have hβ₁' : (β₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ₁
  have hβ₁c : (9 * (β₁ : ℂ)) ≠ 0 := by exact_mod_cast mul_ne_zero (by norm_num) hβ₁
  intro t _
  have h1 := (JacobiElliptic.hasDerivAt_realAnharmonicSnSol hk lam μ ρ t).ofReal_comp
  have h2 := (JacobiElliptic.hasDerivAt_deriv_realAnharmonicSnSol hk hB₁ hlam hμ (ρ :=
    ρ) t).ofReal_comp
  have hderiv : deriv (JacobiElliptic.realAnharmonicSnSol k lam μ ρ) t =
      μ * lam * TauCeti.Real.jacobiCn k (lam * t + ρ) * TauCeti.Real.jacobiDn k (lam * t + ρ) :=
    (JacobiElliptic.hasDerivAt_realAnharmonicSnSol hk lam μ ρ t).deriv
  rw [hasDerivAt_fin2_iff]
  simp only [auxAnharmonicVec_zero, auxAnharmonicVec_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  refine ⟨h1.congr_deriv (by rw [hderiv]; push_cast; field_simp [hβ₁', hβ₁c]; ring),
    (((h2.sub_const (3 * (β₀ : ℂ) / 2)).const_mul 2).div_const (9 * (β₁ : ℂ))).congr_deriv
      (by push_cast; field_simp [hβ₁', hβ₁c]; ring)⟩

end Papers.arxiv_1904_02151

end

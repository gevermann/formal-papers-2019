module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Calogero, Farrin Payandeh,
   "Polynomials with Multiple Zeros and Solvable Dynamical Systems including Models in the Plane
   with Polynomial Interactions", arXiv:1904.00496 (arXiv:1904.00496v1),
   https://arxiv.org/abs/1904.00496v1, DOI: https://doi.org/10.1063/1.5082249. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1904_00496.QuarticDoubleRoots
public import Papers.arxiv_1904_00496.QuarticTripleRoot
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Algebra.Polynomial.AlgebraMap

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Quartic Polynomiality Criteria and Representative Quadratic Systems (`arXiv:1904.00496v1`)

Multivariate polynomiality divisibility criteria in $\mathbb{C}[X_0, X_1]$ and the representative
solvable quadratic planar ODE systems of Subsections 3.1 and 3.2 of `arXiv:1904.00496v1`, proved
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1904_00496.case1_poly_criterion_dvd`,
  `Papers.arxiv_1904_00496.case1_poly_rhs_exists`: polynomiality criterion and polynomial
  right-hand side existence for Case (i) (`\mu_1 = 3, \mu_2 = 1`).
- `Papers.arxiv_1904_00496.case1_example_satisfies_conPol`,
  `Papers.arxiv_1904_00496.case1_example_y_ode_of_x_ode`,
  `Papers.arxiv_1904_00496.case1_example_x_ode_of_y_ode`,
  `Papers.arxiv_1904_00496.case1_example_ode_iff`,
  `Papers.arxiv_1904_00496.case1_remark312_minus_sign_counterexample`: Subsection 3.1
  representative quadratic system and Remark 3.1-2 sign discrepancy witness.
- `Papers.arxiv_1904_00496.case2_poly_criterion_dvd`,
  `Papers.arxiv_1904_00496.case2_poly_rhs_exists`: polynomiality criterion and polynomial
  right-hand side existence for Case (ii) (`\mu_1 = \mu_2 = 2`).
- `Papers.arxiv_1904_00496.case2_example_y_ode_of_x_ode`,
  `Papers.arxiv_1904_00496.case2_example_x_ode_of_y_ode`,
  `Papers.arxiv_1904_00496.case2_example_ode_iff`: Subsection 3.2 representative symmetric
  quadratic system.

## Source correspondence

Anchored to `main.tex` (`arXiv:1904.00496v1`):
- Subsection 3.1 (Eq. (17) (`311y1y2dot`, `main.tex:574`), Eqs. (18a)–(18b) (`311x1dot`,
  `311x2dot`, `main.tex:582–594`), Eq. (19) (`31ConPol`, `main.tex:606`), Eqs. (20a)–(20b)
  (`M4N2f12a`, `M4N2falphabeta`, `main.tex:621–629`), Eqs. (21a)–(21b) (`311x1x2dot`,
  `main.tex:640–648`), Remark 3.1-2, Eqs. (22)–(23b) (`main.tex:664–682`); lines 574–682).
- Subsection 3.2 (Eq. (26) (`312x1x2dot`, `main.tex:757`); lines 750–766).

## Formalization Notes

- Subsection 3.1, Remark 3.1-2, Eq. (22) (`main.tex:669`, `arXiv:1904.00496v1`): the printed
  coefficient `- 32 β₁ / 9` multiplying `y₂` in the `dy₁` equation is repaired to `+ 32 β₁ / 9`,
  matching Eqs. (20a)–(20b) (`M4N2f12a`, `M4N2falphabeta`, `main.tex:621–629`)
  (`case1_example_ode_iff`, `case1_remark312_minus_sign_counterexample`).
-/

public section

namespace Papers.arxiv_1904_00496

private lemma finTwo_aeval_bind₁ {S : Type*} [CommSemiring S] [Algebra ℂ S] (v : Fin 2 → S)
    (σ : Fin 2 → MvPolynomial (Fin 2) ℂ) (f : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial.aeval v (MvPolynomial.bind₁ σ f) =
      MvPolynomial.aeval (fun i ↦ MvPolynomial.aeval v (σ i)) f := by
  have hcomp :
      (MvPolynomial.aeval v).comp (MvPolynomial.bind₁ σ) =
        MvPolynomial.aeval (fun i ↦ MvPolynomial.aeval v (σ i)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp
  exact AlgHom.congr_fun hcomp f

private lemma finTwo_sub_dvd_of_aeval_diag_eq_zero (P : MvPolynomial (Fin 2) ℂ)
    (h : MvPolynomial.aeval (![Polynomial.X, Polynomial.X] : Fin 2 → Polynomial ℂ) P = 0) :
    (MvPolynomial.X 0 - MvPolynomial.X 1) ∣ P := by
  let e : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] Polynomial (MvPolynomial (Fin 1) ℂ) :=
    MvPolynomial.finSuccEquiv ℂ 1
  let φ : MvPolynomial (Fin 1) ℂ →ₐ[ℂ] Polynomial ℂ :=
    MvPolynomial.aeval (![Polynomial.X] : Fin 1 → Polynomial ℂ)
  let ψ : Polynomial ℂ →ₐ[ℂ] MvPolynomial (Fin 1) ℂ := Polynomial.aeval (MvPolynomial.X 0)
  have hψφ : ∀ q : MvPolynomial (Fin 1) ℂ, ψ (φ q) = q := by
    intro q
    have hcomp : ψ.comp φ = AlgHom.id ℂ (MvPolynomial (Fin 1) ℂ) := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [Fin.fin_one_eq_zero i]
      simp [φ, ψ]
    exact AlgHom.congr_fun hcomp q
  have hX1 : e (MvPolynomial.X (1 : Fin 2)) = Polynomial.C (MvPolynomial.X 0) :=
    MvPolynomial.finSuccEquiv_X_succ (R := ℂ) (n := 1) (j := 0)
  have hX0 : e (MvPolynomial.X (0 : Fin 2)) = Polynomial.X :=
    MvPolynomial.finSuccEquiv_X_zero (R := ℂ) (n := 1)
  have hC : ∀ c : ℂ, e (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := fun c ↦ by
    simp [e, MvPolynomial.finSuccEquiv_apply]
  have hdiag :
      ∀ Q : MvPolynomial (Fin 2) ℂ,
        φ ((e Q).eval (MvPolynomial.X 0)) =
          MvPolynomial.aeval (![Polynomial.X, Polynomial.X] : Fin 2 → Polynomial ℂ) Q := by
    intro Q
    let lhs : MvPolynomial (Fin 2) ℂ →+* Polynomial ℂ :=
      φ.toRingHom.comp ((Polynomial.evalRingHom (MvPolynomial.X 0)).comp e.toRingHom)
    have hlhs : lhs =
        (MvPolynomial.aeval (![Polynomial.X, Polynomial.X] : Fin 2 → Polynomial ℂ)).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [lhs, RingHom.comp_apply, Polynomial.coe_evalRingHom, AlgHom.toRingHom_eq_coe,
          RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, AlgEquiv.coe_toRingEquiv, hC,
          Polynomial.eval_C, MvPolynomial.aeval_C, Polynomial.algebraMap_eq, φ]
      · intro i
        fin_cases i
        · simp only [lhs, RingHom.comp_apply, Polynomial.coe_evalRingHom, AlgHom.toRingHom_eq_coe,
            RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, AlgEquiv.coe_toRingEquiv, Fin.zero_eta,
            Fin.isValue, hX0, Polynomial.eval_X, MvPolynomial.aeval_X, Matrix.cons_val_zero, φ]
        · simp only [lhs, RingHom.comp_apply, Polynomial.coe_evalRingHom, AlgHom.toRingHom_eq_coe,
            RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, AlgEquiv.coe_toRingEquiv, Fin.mk_one,
            Fin.isValue, hX1, Polynomial.eval_C, MvPolynomial.aeval_X, Matrix.cons_val_zero,
            Matrix.cons_val_one, φ]
    exact RingHom.congr_fun hlhs Q
  have hroot : (e P).IsRoot (MvPolynomial.X 0) := by
    rw [Polynomial.IsRoot]
    have h0 : φ ((e P).eval (MvPolynomial.X 0)) = 0 := by rw [hdiag P, h]
    calc
      (e P).eval (MvPolynomial.X 0) = ψ (φ ((e P).eval (MvPolynomial.X 0))) := (hψφ _).symm
      _ = ψ 0 := by rw [h0]
      _ = 0 := map_zero ψ
  obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  refine ⟨e.symm Q, ?_⟩
  have he : e (MvPolynomial.X 0 - MvPolynomial.X 1) =
      Polynomial.X - Polynomial.C (MvPolynomial.X 0) := by
    rw [map_sub, hX0, hX1]
  have hsymm : e.symm (Polynomial.X - Polynomial.C (MvPolynomial.X 0)) =
      MvPolynomial.X 0 - MvPolynomial.X 1 :=
    (e.symm_apply_eq).mpr he.symm
  calc
    P = e.symm (e P) := (e.symm_apply_apply P).symm
    _ = e.symm ((Polynomial.X - Polynomial.C (MvPolynomial.X 0)) * Q) := by rw [hQ]
    _ = e.symm (Polynomial.X - Polynomial.C (MvPolynomial.X 0)) * e.symm Q := map_mul e.symm _ _
    _ = (MvPolynomial.X 0 - MvPolynomial.X 1) * e.symm Q := by rw [hsymm]

/-- Sufficient polynomiality criterion in the `(3, 1)` case: if
`3 X f₁(-4 X, 6 X^2) + f₂(-4 X, 6 X^2) = 0`, then both numerators of the `(y₁, y₂)`-inverted
evolution system are divisible by `X 0 - X 1` in `MvPolynomial (Fin 2) ℂ`. -/
theorem case1_poly_criterion_dvd (f₁ f₂ : MvPolynomial (Fin 2) ℂ)
    (hpol : 3 * Polynomial.X *
        MvPolynomial.aeval (![-4 * Polynomial.X, 6 * Polynomial.X ^ 2] : Fin 2 → Polynomial ℂ) f₁ +
      MvPolynomial.aeval (![-4 * Polynomial.X, 6 * Polynomial.X ^ 2] : Fin 2 → Polynomial ℂ) f₂ =
        0) :
    (MvPolynomial.X (0 : Fin 2) - MvPolynomial.X 1) ∣
      (3 * MvPolynomial.X 0 *
          MvPolynomial.bind₁
            ![-(3 * MvPolynomial.X 0 + MvPolynomial.X 1),
              3 * MvPolynomial.X 0 * (MvPolynomial.X 0 + MvPolynomial.X 1)] f₁ +
        MvPolynomial.bind₁
          ![-(3 * MvPolynomial.X 0 + MvPolynomial.X 1),
            3 * MvPolynomial.X 0 * (MvPolynomial.X 0 + MvPolynomial.X 1)] f₂) ∧
    (MvPolynomial.X (0 : Fin 2) - MvPolynomial.X 1) ∣
      ((2 * MvPolynomial.X 0 + MvPolynomial.X 1) *
          MvPolynomial.bind₁
            ![-(3 * MvPolynomial.X 0 + MvPolynomial.X 1),
              3 * MvPolynomial.X 0 * (MvPolynomial.X 0 + MvPolynomial.X 1)] f₁ +
        MvPolynomial.bind₁
          ![-(3 * MvPolynomial.X 0 + MvPolynomial.X 1),
            3 * MvPolynomial.X 0 * (MvPolynomial.X 0 + MvPolynomial.X 1)] f₂) := by
  set σ : Fin 2 → MvPolynomial (Fin 2) ℂ :=
    ![-(3 * MvPolynomial.X 0 + MvPolynomial.X 1),
      3 * MvPolynomial.X 0 * (MvPolynomial.X 0 + MvPolynomial.X 1)]
  have hσ :
      (fun i ↦ MvPolynomial.aeval (![Polynomial.X, Polynomial.X] : Fin 2 → Polynomial ℂ) (σ i)) =
        (![-4 * Polynomial.X, 6 * Polynomial.X ^ 2] : Fin 2 → Polynomial ℂ) := by
    funext i; fin_cases i <;> (simp [σ]; ring)
  constructor
  · apply finTwo_sub_dvd_of_aeval_diag_eq_zero
    simp only [map_add, map_mul, map_ofNat, MvPolynomial.aeval_X, Matrix.cons_val_zero,
      finTwo_aeval_bind₁, hσ]
    exact hpol
  · apply finTwo_sub_dvd_of_aeval_diag_eq_zero
    simp only [map_add, map_mul, map_ofNat, MvPolynomial.aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, finTwo_aeval_bind₁, hσ]
    linear_combination hpol

/-- Polynomial right-hand sides for the `(3, 1)` dynamical system under the polynomiality
criterion: there exist `P₁, P₂ ∈ ℂ[X₀, X₁]` matching the rational expressions of the inverted
ODEs on all pairs `x₁ ≠ x₂`. -/
theorem case1_poly_rhs_exists (f₁ f₂ : MvPolynomial (Fin 2) ℂ)
    (hpol : 3 * Polynomial.X *
        MvPolynomial.aeval (![-4 * Polynomial.X, 6 * Polynomial.X ^ 2] : Fin 2 → Polynomial ℂ) f₁ +
      MvPolynomial.aeval (![-4 * Polynomial.X, 6 * Polynomial.X ^ 2] : Fin 2 → Polynomial ℂ) f₂ =
        0) :
    ∃ P₁ P₂ : MvPolynomial (Fin 2) ℂ, ∀ x₁ x₂ : ℂ, x₁ ≠ x₂ →
      -(3 * x₁ * MvPolynomial.aeval ![y1Case1 x₁ x₂, y2Case1 x₁ x₂] f₁ +
          MvPolynomial.aeval ![y1Case1 x₁ x₂, y2Case1 x₁ x₂] f₂) / (3 * (x₁ - x₂)) =
        MvPolynomial.aeval ![x₁, x₂] P₁ ∧
      ((2 * x₁ + x₂) * MvPolynomial.aeval ![y1Case1 x₁ x₂, y2Case1 x₁ x₂] f₁ +
          MvPolynomial.aeval ![y1Case1 x₁ x₂, y2Case1 x₁ x₂] f₂) / (x₁ - x₂) =
        MvPolynomial.aeval ![x₁, x₂] P₂ := by
  obtain ⟨⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩⟩ := case1_poly_criterion_dvd f₁ f₂ hpol
  refine ⟨MvPolynomial.C (-1 / 3 : ℂ) * q₁, q₂, fun x₁ x₂ hne ↦ ?_⟩
  have hsub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hne
  have hσ : (fun i : Fin 2 ↦ MvPolynomial.aeval ![x₁, x₂]
      ((![-(3 * MvPolynomial.X 0 + MvPolynomial.X 1),
        3 * MvPolynomial.X 0 * (MvPolynomial.X 0 + MvPolynomial.X 1)] :
          Fin 2 → MvPolynomial (Fin 2) ℂ) i)) =
      ![y1Case1 x₁ x₂, y2Case1 x₁ x₂] := by
    funext i; fin_cases i <;> simp [y1Case1_def, y2Case1_def]
  have hev₁ := congrArg (MvPolynomial.aeval ![x₁, x₂]) hq₁
  have hev₂ := congrArg (MvPolynomial.aeval ![x₁, x₂]) hq₂
  simp only [map_add, map_mul, map_sub, map_ofNat, MvPolynomial.aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, finTwo_aeval_bind₁, hσ] at hev₁ hev₂
  constructor
  · rw [hev₁]
    simp only [map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
    field_simp
  · rw [hev₂]
    field_simp

/-- The representative cubic polynomial vector field
`f₁(y₁, y₂) = (4/3) β₀ + (32/9) β₁ y₂`, `f₂(y₁, y₂) = β₀ y₁ + β₁ y₁^3` satisfies the
polynomiality condition `3 X f₁(-4 X, 6 X^2) + f₂(-4 X, 6 X^2) = 0`. -/
theorem case1_example_satisfies_conPol (β₀ β₁ : ℂ) :
    3 * Polynomial.X *
        MvPolynomial.aeval (![-4 * Polynomial.X, 6 * Polynomial.X ^ 2] : Fin 2 → Polynomial ℂ)
          (MvPolynomial.C ((4 / 3 : ℂ) * β₀) +
            MvPolynomial.C (32 * β₁ / 9) * MvPolynomial.X 1) +
      MvPolynomial.aeval (![-4 * Polynomial.X, 6 * Polynomial.X ^ 2] : Fin 2 → Polynomial ℂ)
        (MvPolynomial.C β₀ * MvPolynomial.X 0 +
          MvPolynomial.C β₁ * MvPolynomial.X 0 ^ 3) = 0 := by
  apply Polynomial.funext
  intro z
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_zero, Polynomial.eval_ofNat, map_add, map_mul, map_pow, MvPolynomial.aeval_C,
    MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.algebraMap_eq,
    Polynomial.eval_C, Polynomial.eval_neg]
  ring

/-- Forward ODE implication for the representative `(3, 1)` quadratic dynamical system:
solutions of `dx₁ = a + b(5 x₁^2 + 10 x₁ x₂ + x₂^2)`, `dx₂ = a + b(17 x₁^2 + 2 x₁ x₂ - 3 x₂^2)`
with `a = -β₀ / 3, b = -β₁ / 3` map under `(y1Case1, y2Case1)` to
`dy₁ = (4/3) β₀ + (32 β₁ / 9) y₂`, `dy₂ = β₀ y₁ + β₁ y₁^3`. -/
theorem case1_example_y_ode_of_x_ode {x₁ x₂ : ℝ → ℂ} {β₀ β₁ a b : ℂ} {t : ℝ}
    (ha : a = -β₀ / 3) (hb : b = -β₁ / 3)
    (hx₁ : HasDerivAt x₁ (a + b * (5 * x₁ t ^ 2 + 10 * x₁ t * x₂ t + x₂ t ^ 2)) t)
    (hx₂ : HasDerivAt x₂ (a + b * (17 * x₁ t ^ 2 + 2 * x₁ t * x₂ t - 3 * x₂ t ^ 2)) t) :
    HasDerivAt (fun s ↦ y1Case1 (x₁ s) (x₂ s))
        ((4 / 3 : ℂ) * β₀ + (32 * β₁ / 9) * y2Case1 (x₁ t) (x₂ t)) t ∧
      HasDerivAt (fun s ↦ y2Case1 (x₁ s) (x₂ s))
        (β₀ * y1Case1 (x₁ t) (x₂ t) + β₁ * y1Case1 (x₁ t) (x₂ t) ^ 3) t := by
  constructor
  · convert hasDerivAt_y1Case1 hx₁ hx₂ using 1
    rw [ha, hb, y2Case1_def]; ring
  · convert hasDerivAt_y2Case1 hx₁ hx₂ using 1
    rw [ha, hb, y1Case1_def]; ring

/-- Converse ODE implication for the representative `(3, 1)` quadratic dynamical system on
distinct zeros `x₁ t ≠ x₂ t`. -/
theorem case1_example_x_ode_of_y_ode {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ β₀ β₁ a b : ℂ} {t : ℝ}
    (ha : a = -β₀ / 3) (hb : b = -β₁ / 3) (hx_ne : x₁ t ≠ x₂ t)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₁ : HasDerivAt (fun s ↦ y1Case1 (x₁ s) (x₂ s))
      ((4 / 3 : ℂ) * β₀ + (32 * β₁ / 9) * y2Case1 (x₁ t) (x₂ t)) t)
    (hy₂ : HasDerivAt (fun s ↦ y2Case1 (x₁ s) (x₂ s))
      (β₀ * y1Case1 (x₁ t) (x₂ t) + β₁ * y1Case1 (x₁ t) (x₂ t) ^ 3) t) :
    dx₁ = a + b * (5 * x₁ t ^ 2 + 10 * x₁ t * x₂ t + x₂ t ^ 2) ∧
      dx₂ = a + b * (17 * x₁ t ^ 2 + 2 * x₁ t * x₂ t - 3 * x₂ t ^ 2) := by
  obtain ⟨h1, h2⟩ := case1_dx1_dx2_of_dy1_dy2 hx₁ hx₂ hy₁ hy₂ hx_ne
  have hsub : x₁ t - x₂ t ≠ 0 := sub_ne_zero.mpr hx_ne
  rw [h1, h2, ha, hb, y1Case1_def, y2Case1_def]
  constructor <;> (field_simp; ring)

/-- Equivalence between the representative `(3, 1)` quadratic `x`-ODE and cubic `y`-ODE at any
point with distinct zeros `x₁ t ≠ x₂ t`. -/
theorem case1_example_ode_iff {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ β₀ β₁ a b : ℂ} {t : ℝ}
    (ha : a = -β₀ / 3) (hb : b = -β₁ / 3) (hx_ne : x₁ t ≠ x₂ t)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t) :
    (dx₁ = a + b * (5 * x₁ t ^ 2 + 10 * x₁ t * x₂ t + x₂ t ^ 2) ∧
        dx₂ = a + b * (17 * x₁ t ^ 2 + 2 * x₁ t * x₂ t - 3 * x₂ t ^ 2)) ↔
      (HasDerivAt (fun s ↦ y1Case1 (x₁ s) (x₂ s))
          ((4 / 3 : ℂ) * β₀ + (32 * β₁ / 9) * y2Case1 (x₁ t) (x₂ t)) t ∧
        HasDerivAt (fun s ↦ y2Case1 (x₁ s) (x₂ s))
          (β₀ * y1Case1 (x₁ t) (x₂ t) + β₁ * y1Case1 (x₁ t) (x₂ t) ^ 3) t) := by
  constructor
  · rintro ⟨rfl, rfl⟩
    exact case1_example_y_ode_of_x_ode ha hb hx₁ hx₂
  · rintro ⟨hy₁, hy₂⟩
    exact case1_example_x_ode_of_y_ode ha hb hx_ne hx₁ hx₂ hy₁ hy₂

/-- Exact analytic solution of the representative `(3, 1)` quadratic ODE on `ℝ \ {1}` with
distinct nonzero zeros refuting the opposite sign `- (32 β₁ / 9) y₂` in the `dy₁` equation. -/
theorem case1_remark312_minus_sign_counterexample :
    ∃ (x₁ x₂ : ℝ → ℂ) (β₀ β₁ a b : ℂ),
      a = -β₀ / 3 ∧ b = -β₁ / 3 ∧
      (∀ t : ℝ, t ≠ 1 → x₁ t ≠ x₂ t) ∧
      (∀ t : ℝ, t ≠ 1 →
        HasDerivAt x₁ (a + b * (5 * x₁ t ^ 2 + 10 * x₁ t * x₂ t + x₂ t ^ 2)) t) ∧
      (∀ t : ℝ, t ≠ 1 →
        HasDerivAt x₂ (a + b * (17 * x₁ t ^ 2 + 2 * x₁ t * x₂ t - 3 * x₂ t ^ 2)) t) ∧
      (∀ t : ℝ, t ≠ 1 →
        ¬ HasDerivAt (fun s ↦ y1Case1 (x₁ s) (x₂ s))
          ((4 / 3 : ℂ) * β₀ - (32 * β₁ / 9) * y2Case1 (x₁ t) (x₂ t)) t) := by
  let r : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
  have hr2 : r ^ 2 = 2 := by
    have h : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h' : (((Real.sqrt 2 : ℝ) ^ 2 : ℝ) : ℂ) = ((2 : ℝ) : ℂ) := congrArg Complex.ofReal h
    simpa only [r, Complex.ofReal_pow, Complex.ofReal_ofNat] using h'
  have hr_ne : r ≠ 0 := by
    intro h0
    have := hr2
    rw [h0] at this
    norm_num at this
  let c₁ : ℂ := (-1 - r) / 16
  let c₂ : ℂ := (-1 + 3 * r) / 16
  let u : ℝ → ℂ := fun t ↦ (1 - (t : ℂ))⁻¹
  let x₁ : ℝ → ℂ := fun t ↦ c₁ * u t
  let x₂ : ℝ → ℂ := fun t ↦ c₂ * u t
  have hu_ne : ∀ t : ℝ, t ≠ 1 → (1 : ℂ) - (t : ℂ) ≠ 0 := by
    intro t ht h0
    apply ht
    have h1 : (t : ℂ) = 1 := (sub_eq_zero.mp h0).symm
    exact_mod_cast h1
  have hu_deriv : ∀ t : ℝ, t ≠ 1 → HasDerivAt u (u t ^ 2) t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 : ℂ) - (s : ℂ)) (-1 : ℂ) t :=
      (Complex.ofRealCLM.hasFDerivAt (x := t)).hasDerivAt.const_sub (1 : ℂ)
    have hinv := h1.inv (hu_ne t ht)
    convert hinv using 1
    simp only [u]; field_simp [hu_ne t ht]
  have hc1_eq : 5 * c₁ ^ 2 + 10 * c₁ * c₂ + c₂ ^ 2 = c₁ := by
    simp only [c₁, c₂]
    linear_combination (-(1 / 16 : ℂ)) * hr2
  have hc2_eq : 17 * c₁ ^ 2 + 2 * c₁ * c₂ - 3 * c₂ ^ 2 = c₂ := by
    simp only [c₁, c₂]
    linear_combination (-(1 / 16 : ℂ)) * hr2
  have hy2_c : y2Case1 c₁ c₂ = -(3 / 128 : ℂ) := by
    simp only [y2Case1_def, c₁, c₂]
    linear_combination (-(3 / 128 : ℂ)) * hr2
  have hx1_ode : ∀ t : ℝ, t ≠ 1 →
      HasDerivAt x₁ (0 + 1 * (5 * x₁ t ^ 2 + 10 * x₁ t * x₂ t + x₂ t ^ 2)) t := by
    intro t ht
    have h := (hu_deriv t ht).const_mul c₁
    convert h using 1
    have hmul : 0 + 1 * (5 * (c₁ * u t) ^ 2 + 10 * (c₁ * u t) * (c₂ * u t) + (c₂ * u t) ^ 2) =
        (5 * c₁ ^ 2 + 10 * c₁ * c₂ + c₂ ^ 2) * u t ^ 2 := by ring
    change 0 + 1 * (5 * (c₁ * u t) ^ 2 + 10 * (c₁ * u t) * (c₂ * u t) + (c₂ * u t) ^ 2) =
        c₁ * u t ^ 2
    rw [hmul, hc1_eq]
  have hx2_ode : ∀ t : ℝ, t ≠ 1 →
      HasDerivAt x₂ (0 + 1 * (17 * x₁ t ^ 2 + 2 * x₁ t * x₂ t - 3 * x₂ t ^ 2)) t := by
    intro t ht
    have h := (hu_deriv t ht).const_mul c₂
    convert h using 1
    have hmul : 0 + 1 * (17 * (c₁ * u t) ^ 2 + 2 * (c₁ * u t) * (c₂ * u t) - 3 * (c₂ * u t) ^ 2) =
        (17 * c₁ ^ 2 + 2 * c₁ * c₂ - 3 * c₂ ^ 2) * u t ^ 2 := by ring
    change 0 + 1 * (17 * (c₁ * u t) ^ 2 + 2 * (c₁ * u t) * (c₂ * u t) - 3 * (c₂ * u t) ^ 2) =
        c₂ * u t ^ 2
    rw [hmul, hc2_eq]
  refine ⟨x₁, x₂, 0, -3, 0, 1, by norm_num, by norm_num, ?_, hx1_ode, hx2_ode, ?_⟩
  · intro t ht hEq
    have hdiff : (c₁ - c₂) * u t = 0 := by
      simpa [x₁, x₂, sub_mul] using sub_eq_zero.mpr hEq
    rcases mul_eq_zero.mp hdiff with hc | hu
    · apply hr_ne
      simp only [c₁, c₂] at hc
      linear_combination (-4 : ℂ) * hc
    · exact inv_ne_zero (hu_ne t ht) hu
  · intro t ht hbad
    have hgood := (case1_example_y_ode_of_x_ode (β₀ := 0) (β₁ := -3) (a := 0) (b := 1)
      (by norm_num) (by norm_num) (hx1_ode t ht) (hx2_ode t ht)).1
    have heq := hbad.unique hgood
    have hy2_val : y2Case1 (x₁ t) (x₂ t) = -(3 / 128 : ℂ) * u t ^ 2 := by
      have hscale : y2Case1 (c₁ * u t) (c₂ * u t) = y2Case1 c₁ c₂ * u t ^ 2 := by
        simp only [y2Case1_def]; ring
      rw [show x₁ t = c₁ * u t from rfl, show x₂ t = c₂ * u t from rfl, hscale, hy2_c]
    rw [hy2_val] at heq
    have hu2 : u t ^ 2 = 0 := by linear_combination (-(2 : ℂ)) * heq
    exact inv_ne_zero (hu_ne t ht) (sq_eq_zero_iff.mp hu2)

/-- Sufficient polynomiality criterion in the `(2, 2)` case: if
`3 X f₁(-4 X, 6 X^2) + f₂(-4 X, 6 X^2) = 0`, then both numerators of the `(y₁, y₂)`-inverted
evolution system are divisible by `X 0 - X 1` in `MvPolynomial (Fin 2) ℂ`. -/
theorem case2_poly_criterion_dvd (f₁ f₂ : MvPolynomial (Fin 2) ℂ)
    (hpol : 3 * Polynomial.X *
        MvPolynomial.aeval (![-4 * Polynomial.X, 6 * Polynomial.X ^ 2] : Fin 2 → Polynomial ℂ) f₁ +
      MvPolynomial.aeval (![-4 * Polynomial.X, 6 * Polynomial.X ^ 2] : Fin 2 → Polynomial ℂ) f₂ =
        0) :
    (MvPolynomial.X (0 : Fin 2) - MvPolynomial.X 1) ∣
      ((2 * MvPolynomial.X 0 + MvPolynomial.X 1) *
          MvPolynomial.bind₁
            ![-2 * (MvPolynomial.X 0 + MvPolynomial.X 1),
              MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 +
                4 * MvPolynomial.X 0 * MvPolynomial.X 1] f₁ +
        MvPolynomial.bind₁
          ![-2 * (MvPolynomial.X 0 + MvPolynomial.X 1),
            MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 +
              4 * MvPolynomial.X 0 * MvPolynomial.X 1] f₂) ∧
    (MvPolynomial.X (0 : Fin 2) - MvPolynomial.X 1) ∣
      ((MvPolynomial.X 0 + 2 * MvPolynomial.X 1) *
          MvPolynomial.bind₁
            ![-2 * (MvPolynomial.X 0 + MvPolynomial.X 1),
              MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 +
                4 * MvPolynomial.X 0 * MvPolynomial.X 1] f₁ +
        MvPolynomial.bind₁
          ![-2 * (MvPolynomial.X 0 + MvPolynomial.X 1),
            MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 +
              4 * MvPolynomial.X 0 * MvPolynomial.X 1] f₂) := by
  set σ : Fin 2 → MvPolynomial (Fin 2) ℂ :=
    ![-2 * (MvPolynomial.X 0 + MvPolynomial.X 1),
      MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + 4 * MvPolynomial.X 0 * MvPolynomial.X 1]
  have hσ :
      (fun i ↦ MvPolynomial.aeval (![Polynomial.X, Polynomial.X] : Fin 2 → Polynomial ℂ) (σ i)) =
        (![-4 * Polynomial.X, 6 * Polynomial.X ^ 2] : Fin 2 → Polynomial ℂ) := by
    funext i; fin_cases i <;> (simp [σ]; ring)
  constructor
  · apply finTwo_sub_dvd_of_aeval_diag_eq_zero
    simp only [map_add, map_mul, map_ofNat, MvPolynomial.aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, finTwo_aeval_bind₁, hσ]
    linear_combination hpol
  · apply finTwo_sub_dvd_of_aeval_diag_eq_zero
    simp only [map_add, map_mul, map_ofNat, MvPolynomial.aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, finTwo_aeval_bind₁, hσ]
    linear_combination hpol

/-- Polynomial right-hand sides for the `(2, 2)` dynamical system under the polynomiality
criterion: there exist `P₁, P₂ ∈ ℂ[X₀, X₁]` matching the rational expressions of the inverted
ODEs on all pairs `x₁ ≠ x₂`. -/
theorem case2_poly_rhs_exists (f₁ f₂ : MvPolynomial (Fin 2) ℂ)
    (hpol : 3 * Polynomial.X *
        MvPolynomial.aeval (![-4 * Polynomial.X, 6 * Polynomial.X ^ 2] : Fin 2 → Polynomial ℂ) f₁ +
      MvPolynomial.aeval (![-4 * Polynomial.X, 6 * Polynomial.X ^ 2] : Fin 2 → Polynomial ℂ) f₂ =
        0) :
    ∃ P₁ P₂ : MvPolynomial (Fin 2) ℂ, ∀ x₁ x₂ : ℂ, x₁ ≠ x₂ →
      -((2 * x₁ + x₂) * MvPolynomial.aeval ![y1Case2 x₁ x₂, y2Case2 x₁ x₂] f₁ +
          MvPolynomial.aeval ![y1Case2 x₁ x₂, y2Case2 x₁ x₂] f₂) / (2 * (x₁ - x₂)) =
        MvPolynomial.aeval ![x₁, x₂] P₁ ∧
      ((x₁ + 2 * x₂) * MvPolynomial.aeval ![y1Case2 x₁ x₂, y2Case2 x₁ x₂] f₁ +
          MvPolynomial.aeval ![y1Case2 x₁ x₂, y2Case2 x₁ x₂] f₂) / (2 * (x₁ - x₂)) =
        MvPolynomial.aeval ![x₁, x₂] P₂ := by
  obtain ⟨⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩⟩ := case2_poly_criterion_dvd f₁ f₂ hpol
  refine ⟨MvPolynomial.C (-1 / 2 : ℂ) * q₁, MvPolynomial.C (1 / 2 : ℂ) * q₂,
    fun x₁ x₂ hne ↦ ?_⟩
  have hsub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hne
  have hσ : (fun i : Fin 2 ↦ MvPolynomial.aeval ![x₁, x₂]
      ((![-2 * (MvPolynomial.X 0 + MvPolynomial.X 1),
        MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 +
          4 * MvPolynomial.X 0 * MvPolynomial.X 1] :
          Fin 2 → MvPolynomial (Fin 2) ℂ) i)) =
      ![y1Case2 x₁ x₂, y2Case2 x₁ x₂] := by
    funext i; fin_cases i <;> simp [y1Case2_def, y2Case2_def]
  have hev₁ := congrArg (MvPolynomial.aeval ![x₁, x₂]) hq₁
  have hev₂ := congrArg (MvPolynomial.aeval ![x₁, x₂]) hq₂
  simp only [map_add, map_mul, map_sub, map_ofNat, MvPolynomial.aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, finTwo_aeval_bind₁, hσ] at hev₁ hev₂
  constructor
  · rw [hev₁]
    simp only [map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
    field_simp
  · rw [hev₂]
    simp only [map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
    field_simp

/-- Forward ODE implication for the representative `(2, 2)` symmetric quadratic dynamical system:
solutions of `dx₁ = a + b(x₁^2 - 8 x₁ x₂ - 5 x₂^2)`, `dx₂ = a + b(x₂^2 - 8 x₂ x₁ - 5 x₁^2)`
with `a = -β₀ / 3, b = 4 β₁ / 9` map under `(y1Case2, y2Case2)` to
`dy₁ = (4/3) β₀ + (32 β₁ / 9) y₂`, `dy₂ = β₀ y₁ + β₁ y₁^3`. -/
theorem case2_example_y_ode_of_x_ode {x₁ x₂ : ℝ → ℂ} {β₀ β₁ a b : ℂ} {t : ℝ}
    (ha : a = -β₀ / 3) (hb : b = 4 * β₁ / 9)
    (hx₁ : HasDerivAt x₁ (a + b * (x₁ t ^ 2 - 8 * x₁ t * x₂ t - 5 * x₂ t ^ 2)) t)
    (hx₂ : HasDerivAt x₂ (a + b * (x₂ t ^ 2 - 8 * x₂ t * x₁ t - 5 * x₁ t ^ 2)) t) :
    HasDerivAt (fun s ↦ y1Case2 (x₁ s) (x₂ s))
        ((4 / 3 : ℂ) * β₀ + (32 * β₁ / 9) * y2Case2 (x₁ t) (x₂ t)) t ∧
      HasDerivAt (fun s ↦ y2Case2 (x₁ s) (x₂ s))
        (β₀ * y1Case2 (x₁ t) (x₂ t) + β₁ * y1Case2 (x₁ t) (x₂ t) ^ 3) t := by
  constructor
  · convert hasDerivAt_y1Case2 hx₁ hx₂ using 1
    rw [ha, hb, y2Case2_def]; ring
  · convert hasDerivAt_y2Case2 hx₁ hx₂ using 1
    rw [ha, hb, y1Case2_def]; ring

/-- Converse ODE implication for the representative `(2, 2)` symmetric quadratic dynamical system
on distinct zeros `x₁ t ≠ x₂ t`. -/
theorem case2_example_x_ode_of_y_ode {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ β₀ β₁ a b : ℂ} {t : ℝ}
    (ha : a = -β₀ / 3) (hb : b = 4 * β₁ / 9) (hx_ne : x₁ t ≠ x₂ t)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₁ : HasDerivAt (fun s ↦ y1Case2 (x₁ s) (x₂ s))
      ((4 / 3 : ℂ) * β₀ + (32 * β₁ / 9) * y2Case2 (x₁ t) (x₂ t)) t)
    (hy₂ : HasDerivAt (fun s ↦ y2Case2 (x₁ s) (x₂ s))
      (β₀ * y1Case2 (x₁ t) (x₂ t) + β₁ * y1Case2 (x₁ t) (x₂ t) ^ 3) t) :
    dx₁ = a + b * (x₁ t ^ 2 - 8 * x₁ t * x₂ t - 5 * x₂ t ^ 2) ∧
      dx₂ = a + b * (x₂ t ^ 2 - 8 * x₂ t * x₁ t - 5 * x₁ t ^ 2) := by
  obtain ⟨h1, h2⟩ := case2_dx1_dx2_of_dy1_dy2 hx₁ hx₂ hy₁ hy₂ hx_ne
  have hsub : x₁ t - x₂ t ≠ 0 := sub_ne_zero.mpr hx_ne
  rw [h1, h2, ha, hb, y1Case2_def, y2Case2_def]
  constructor <;> (field_simp; ring)

/-- Equivalence between the representative `(2, 2)` symmetric quadratic `x`-ODE and cubic `y`-ODE
at any point with distinct zeros `x₁ t ≠ x₂ t`. -/
theorem case2_example_ode_iff {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ β₀ β₁ a b : ℂ} {t : ℝ}
    (ha : a = -β₀ / 3) (hb : b = 4 * β₁ / 9) (hx_ne : x₁ t ≠ x₂ t)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t) :
    (dx₁ = a + b * (x₁ t ^ 2 - 8 * x₁ t * x₂ t - 5 * x₂ t ^ 2) ∧
        dx₂ = a + b * (x₂ t ^ 2 - 8 * x₂ t * x₁ t - 5 * x₁ t ^ 2)) ↔
      (HasDerivAt (fun s ↦ y1Case2 (x₁ s) (x₂ s))
          ((4 / 3 : ℂ) * β₀ + (32 * β₁ / 9) * y2Case2 (x₁ t) (x₂ t)) t ∧
        HasDerivAt (fun s ↦ y2Case2 (x₁ s) (x₂ s))
          (β₀ * y1Case2 (x₁ t) (x₂ t) + β₁ * y1Case2 (x₁ t) (x₂ t) ^ 3) t) := by
  constructor
  · rintro ⟨rfl, rfl⟩
    exact case2_example_y_ode_of_x_ode ha hb hx₁ hx₂
  · rintro ⟨hy₁, hy₂⟩
    exact case2_example_x_ode_of_y_ode ha hb hx_ne hx₁ hx₂ hy₁ hy₂

end Papers.arxiv_1904_00496

end


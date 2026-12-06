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

public import Papers.arxiv_1904_00496.Defs
public import Papers.arxiv_1904_00496.QuarticTripleRoot
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Quadratic Reshuffles, Sylvester Resultant, and Exponential Time-Change (`arXiv:1904.00496v1`)

Homogeneous quadratic base family, invertible linear reshuffles, Sylvester resultant common-zero
criterion (Remark 5.3), and exponential time-change transformations (Remarks 5-2 and 5-4) from
Section 5 of `arXiv:1904.00496v1`, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1904_00496.quadCoeffBase_sum_eq`,
  `Papers.arxiv_1904_00496.quadCoeffBase_common_zero`,
  `Papers.arxiv_1904_00496.hasDerivAt_y1_y2_of_quadCoeffBase`,
  `Papers.arxiv_1904_00496.hasDerivAt_quadCoeffBase_of_y1_y2`,
  `Papers.arxiv_1904_00496.hasDerivAt_y1Case1_y2Case1_of_quadCoeffBase`.
- `Papers.arxiv_1904_00496.linearReshuffle_inv_fst`,
  `Papers.arxiv_1904_00496.linearReshuffle_inv_snd`,
  `Papers.arxiv_1904_00496.reshuffleCoeffs_rhs1`,
  `Papers.arxiv_1904_00496.reshuffleCoeffs_rhs2`,
  `Papers.arxiv_1904_00496.hasDerivAt_reshuffleCoeffs`,
  `Papers.arxiv_1904_00496.hasDerivAt_of_reshuffleCoeffs`.
- `Papers.arxiv_1904_00496.QuadSystemCoeffs.resultant_eq_zero_iff`,
  `Papers.arxiv_1904_00496.reshuffleCoeffs_quadCoeffBase_resultant_eq_zero`,
  `Papers.arxiv_1904_00496.not_exists_reshuffleCoeffs_quadCoeffBase_of_resultant_ne_zero`,
  `Papers.arxiv_1904_00496.diagonalQuadCoeffs_not_reshuffle`.
- `Papers.arxiv_1904_00496.hasDerivAt_expTimeChange_sub`,
  `Papers.arxiv_1904_00496.hasDerivAt_expTimeChange`,
  `Papers.arxiv_1904_00496.printed_expTimeChange_counterexample`,
  `Papers.arxiv_1904_00496.periodic_exp_I_mul`, `Papers.arxiv_1904_00496.periodic_tau_I_mul`,
  `Papers.arxiv_1904_00496.periodic_expTimeChange_I_mul`,
  `Papers.arxiv_1904_00496.periodic_nat_mul_two_pi_div_norm`.

## Source correspondence

Anchored to `main.tex` (`arXiv:1904.00496v1`, Section 5):
Eqs. (72a)–(72c) (`5xndotaa`, `5xndota`, `5xndotb`, `main.tex:1898–1914`), Eq. (73) (`5CC`,
`main.tex:1924`), Eqs. (74)–(75) (`5Xx`, `5Isochr`, `main.tex:1941–1949`), Eqs. (76a)–(76c) (`5zxa`,
`5xz`, `5D`, `main.tex:1968–1979`), Eq. (77) (`5zndot`, `main.tex:1983`), Eqs. (78a)–(78c) (`5an1`,
`main.tex:1993–2013`), Remark 5.3 Eq. (79) (`Conda`, `main.tex:2033`), and Eqs. (80a)–(80b) (`5Zz`,
`52zndot`, `main.tex:2046–2053`).

## Formalization Notes

- Remarks 5-2 and 5-4, lines 1942 and 2047 (`arXiv:1904.00496v1`): $\tau(t) = (\exp(a t) - 1)/a$
  (or $\exp(a t)/a$) for $a \neq 0$ removes the extra chain-rule factor $a$ on quadratic terms
  (`hasDerivAt_expTimeChange_sub`, `printed_expTimeChange_counterexample`).
-/

public section

namespace Papers.arxiv_1904_00496

open Complex

/-- The coefficient sums of the two equations in the base quadratic model coincide:
$c_{11} + c_{12} + c_{13} = c_{21} + c_{22} + c_{23}$. -/
theorem quadCoeffBase_sum_eq (a₂ b₂ : ℂ) :
    (quadCoeffBase a₂ b₂).a11 + (quadCoeffBase a₂ b₂).a12 + (quadCoeffBase a₂ b₂).a13 =
      (quadCoeffBase a₂ b₂).a21 + (quadCoeffBase a₂ b₂).a22 + (quadCoeffBase a₂ b₂).a23 := by
  simp only [quadCoeffBase_a11, quadCoeffBase_a12, quadCoeffBase_a13,
    quadCoeffBase_a21, quadCoeffBase_a22, quadCoeffBase_a23]
  ring

/-- Both homogeneous quadratic forms of the base model vanish simultaneously whenever
$3 x_1 + x_2 = 0$. -/
theorem quadCoeffBase_common_zero (a₂ b₂ x₁ x₂ : ℂ) (hX : 3 * x₁ + x₂ = 0) :
    (quadCoeffBase a₂ b₂).rhs1 x₁ x₂ = 0 ∧ (quadCoeffBase a₂ b₂).rhs2 x₁ x₂ = 0 := by
  rw [quadCoeffBase_rhs1, quadCoeffBase_rhs2, hX]
  simp

/-- Forward reduction to the solvable $(y_1, y_2)$ system: if $(x_1, x_2)$ solves the base quadratic
system at $t$, then $y_1 = -(3 x_1 + x_2)$ and $y_2 = 3 x_1 (x_1 + x_2)$ satisfy
$\dot{y}_1 = -(a_2 + 4 b_2) y_1^2$ and $\dot{y}_2 = -2 a_2 y_2 y_1 - 3 b_2 y_1^3$. -/
theorem hasDerivAt_y1_y2_of_quadCoeffBase {a₂ b₂ : ℂ} {x₁ x₂ : ℂ → ℂ} {t : ℂ}
    (hx₁ : HasDerivAt x₁ ((quadCoeffBase a₂ b₂).rhs1 (x₁ t) (x₂ t)) t)
    (hx₂ : HasDerivAt x₂ ((quadCoeffBase a₂ b₂).rhs2 (x₁ t) (x₂ t)) t) :
    let y₁ : ℂ → ℂ := fun s ↦ -(3 * x₁ s + x₂ s)
    let y₂ : ℂ → ℂ := fun s ↦ 3 * x₁ s * (x₁ s + x₂ s)
    HasDerivAt y₁ (-(a₂ + 4 * b₂) * y₁ t ^ 2) t ∧
      HasDerivAt y₂ (-2 * a₂ * y₂ t * y₁ t - 3 * b₂ * y₁ t ^ 3) t := by
  dsimp only
  constructor
  · have h1 := ((hx₁.const_mul 3).add hx₂).neg
    convert h1 using 1
    rw [quadCoeffBase_rhs1, quadCoeffBase_rhs2]
    ring
  · have h2 := (hx₁.const_mul 3).mul (hx₁.add hx₂)
    convert h2 using 1
    rw [Pi.add_apply, quadCoeffBase_rhs1, quadCoeffBase_rhs2]
    ring

/-- Converse reduction from the solvable $(y_1, y_2)$ system back to $(x_1, x_2)$: if $x_1, x_2$ are
differentiable at $t$ with $x_1(t) \neq x_2(t)$ and $y_1 = -(3 x_1 + x_2)$,
$y_2 = 3 x_1 (x_1 + x_2)$ satisfy $\dot{y}_1 = -(a_2 + 4 b_2) y_1^2$ and
$\dot{y}_2 = -2 a_2 y_2 y_1 - 3 b_2 y_1^3$ at $t$, then $(x_1, x_2)$ solves the base quadratic
system at $t$. -/
theorem hasDerivAt_quadCoeffBase_of_y1_y2 {a₂ b₂ : ℂ} {x₁ x₂ : ℂ → ℂ} {t : ℂ}
    (hdx₁ : DifferentiableAt ℂ x₁ t) (hdx₂ : DifferentiableAt ℂ x₂ t)
    (hne : x₁ t ≠ x₂ t)
    (hy₁ : HasDerivAt (fun s ↦ -(3 * x₁ s + x₂ s))
      (-(a₂ + 4 * b₂) * (-(3 * x₁ t + x₂ t)) ^ 2) t)
    (hy₂ : HasDerivAt (fun s ↦ 3 * x₁ s * (x₁ s + x₂ s))
      (-2 * a₂ * (3 * x₁ t * (x₁ t + x₂ t)) * (-(3 * x₁ t + x₂ t)) -
        3 * b₂ * (-(3 * x₁ t + x₂ t)) ^ 3) t) :
    HasDerivAt x₁ ((quadCoeffBase a₂ b₂).rhs1 (x₁ t) (x₂ t)) t ∧
      HasDerivAt x₂ ((quadCoeffBase a₂ b₂).rhs2 (x₁ t) (x₂ t)) t := by
  set d₁ := deriv x₁ t
  set d₂ := deriv x₂ t
  have hx₁ : HasDerivAt x₁ d₁ t := hdx₁.hasDerivAt
  have hx₂ : HasDerivAt x₂ d₂ t := hdx₂.hasDerivAt
  have heq₁ : -(3 * d₁ + d₂) = -(a₂ + 4 * b₂) * (-(3 * x₁ t + x₂ t)) ^ 2 :=
    (((hx₁.const_mul 3).add hx₂).neg).unique hy₁
  have heq₂ : 3 * d₁ * (x₁ t + x₂ t) + 3 * x₁ t * (d₁ + d₂) =
      -2 * a₂ * (3 * x₁ t * (x₁ t + x₂ t)) * (-(3 * x₁ t + x₂ t)) -
        3 * b₂ * (-(3 * x₁ t + x₂ t)) ^ 3 :=
    ((hx₁.const_mul 3).mul (hx₁.add hx₂)).unique hy₂
  have hsub : x₁ t - x₂ t ≠ 0 := sub_ne_zero.mpr hne
  have hmul : 3 * (x₁ t - x₂ t) * (d₁ - (quadCoeffBase a₂ b₂).rhs1 (x₁ t) (x₂ t)) = 0 := by
    rw [quadCoeffBase_rhs1]
    linear_combination -3 * x₁ t * heq₁ - heq₂
  have hd₁ : d₁ = (quadCoeffBase a₂ b₂).rhs1 (x₁ t) (x₂ t) := by
    have hfactor : 3 * (x₁ t - x₂ t) ≠ 0 := mul_ne_zero (by norm_num) hsub
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hfactor)
  have hd₂ : d₂ = (quadCoeffBase a₂ b₂).rhs2 (x₁ t) (x₂ t) := by
    rw [quadCoeffBase_rhs2]
    have h1 : d₁ = (a₂ * x₁ t + b₂ * (3 * x₁ t + x₂ t)) * (3 * x₁ t + x₂ t) := by
      rwa [quadCoeffBase_rhs1] at hd₁
    linear_combination -heq₁ - 3 * h1
  exact ⟨hd₁ ▸ hx₁, hd₂ ▸ hx₂⟩


/-- First Cramer inversion identity for the 2D linear reshuffle when $\det A \neq 0$. -/
theorem linearReshuffle_inv_fst (A : Matrix (Fin 2) (Fin 2) ℂ) (hdet : A.det ≠ 0) (x₁ x₂ : ℂ) :
    (A 1 1 * (A 0 0 * x₁ + A 0 1 * x₂) - A 0 1 * (A 1 0 * x₁ + A 1 1 * x₂)) / A.det = x₁ := by
  have hdet' : A 0 0 * A 1 1 - A 0 1 * A 1 0 ≠ 0 := by
    simpa [Matrix.det_fin_two] using hdet
  rw [Matrix.det_fin_two, div_eq_iff hdet']
  ring

/-- Second Cramer inversion identity for the 2D linear reshuffle when $\det A \neq 0$. -/
theorem linearReshuffle_inv_snd (A : Matrix (Fin 2) (Fin 2) ℂ) (hdet : A.det ≠ 0) (x₁ x₂ : ℂ) :
    (-A 1 0 * (A 0 0 * x₁ + A 0 1 * x₂) + A 0 0 * (A 1 0 * x₁ + A 1 1 * x₂)) / A.det = x₂ := by
  have hdet' : A 0 0 * A 1 1 - A 0 1 * A 1 0 ≠ 0 := by
    simpa [Matrix.det_fin_two] using hdet
  rw [Matrix.det_fin_two, div_eq_iff hdet']
  ring

/-- Evaluation identity for the first right-hand side of `reshuffleCoeffs A c` at $z = A x$. -/
theorem reshuffleCoeffs_rhs1 (A : Matrix (Fin 2) (Fin 2) ℂ) (hdet : A.det ≠ 0)
    (c : QuadSystemCoeffs) (x₁ x₂ : ℂ) :
    (reshuffleCoeffs A c).rhs1 (A 0 0 * x₁ + A 0 1 * x₂) (A 1 0 * x₁ + A 1 1 * x₂) =
      A 0 0 * c.rhs1 x₁ x₂ + A 0 1 * c.rhs2 x₁ x₂ := by
  have hdet' : A 0 0 * A 1 1 - A 0 1 * A 1 0 ≠ 0 := by
    simpa [Matrix.det_fin_two] using hdet
  simp only [QuadSystemCoeffs.rhs1_def, QuadSystemCoeffs.rhs2_def,
    reshuffleCoeffs_a11, reshuffleCoeffs_a12, reshuffleCoeffs_a13, Matrix.det_fin_two]
  field_simp [hdet']
  ring

/-- Evaluation identity for the second right-hand side of `reshuffleCoeffs A c` at $z = A x$. -/
theorem reshuffleCoeffs_rhs2 (A : Matrix (Fin 2) (Fin 2) ℂ) (hdet : A.det ≠ 0)
    (c : QuadSystemCoeffs) (x₁ x₂ : ℂ) :
    (reshuffleCoeffs A c).rhs2 (A 0 0 * x₁ + A 0 1 * x₂) (A 1 0 * x₁ + A 1 1 * x₂) =
      A 1 0 * c.rhs1 x₁ x₂ + A 1 1 * c.rhs2 x₁ x₂ := by
  have hdet' : A 0 0 * A 1 1 - A 0 1 * A 1 0 ≠ 0 := by
    simpa [Matrix.det_fin_two] using hdet
  simp only [QuadSystemCoeffs.rhs1_def, QuadSystemCoeffs.rhs2_def,
    reshuffleCoeffs_a21, reshuffleCoeffs_a22, reshuffleCoeffs_a23, Matrix.det_fin_two]
  field_simp [hdet']
  ring

/-- Forward ODE transformation under an invertible linear reshuffle: if $(x_1, x_2)$ solves the
quadratic system with coefficients `c` at $t$, then $z = A x$ solves the quadratic system with
coefficients `reshuffleCoeffs A c` at $t$. -/
theorem hasDerivAt_reshuffleCoeffs {A : Matrix (Fin 2) (Fin 2) ℂ} (hdet : A.det ≠ 0)
    {c : QuadSystemCoeffs} {x₁ x₂ : ℂ → ℂ} {t : ℂ}
    (hx₁ : HasDerivAt x₁ (c.rhs1 (x₁ t) (x₂ t)) t)
    (hx₂ : HasDerivAt x₂ (c.rhs2 (x₁ t) (x₂ t)) t) :
    let z₁ : ℂ → ℂ := fun s ↦ A 0 0 * x₁ s + A 0 1 * x₂ s
    let z₂ : ℂ → ℂ := fun s ↦ A 1 0 * x₁ s + A 1 1 * x₂ s
    HasDerivAt z₁ ((reshuffleCoeffs A c).rhs1 (z₁ t) (z₂ t)) t ∧
      HasDerivAt z₂ ((reshuffleCoeffs A c).rhs2 (z₁ t) (z₂ t)) t := by
  dsimp only
  constructor
  · rw [reshuffleCoeffs_rhs1 A hdet c]
    exact (hx₁.const_mul (A 0 0)).add (hx₂.const_mul (A 0 1))
  · rw [reshuffleCoeffs_rhs2 A hdet c]
    exact (hx₁.const_mul (A 1 0)).add (hx₂.const_mul (A 1 1))

/-- Converse ODE transformation under an invertible linear reshuffle: if $z = A x$ solves the
reshuffled quadratic system with coefficients `reshuffleCoeffs A c` at $t$ and $\det A \neq 0$, then
$(x_1, x_2)$ solves the original quadratic system with coefficients `c` at $t$. -/
theorem hasDerivAt_of_reshuffleCoeffs {A : Matrix (Fin 2) (Fin 2) ℂ} (hdet : A.det ≠ 0)
    {c : QuadSystemCoeffs} {x₁ x₂ : ℂ → ℂ} {t : ℂ}
    (hz₁ : HasDerivAt (fun s ↦ A 0 0 * x₁ s + A 0 1 * x₂ s)
      ((reshuffleCoeffs A c).rhs1 (A 0 0 * x₁ t + A 0 1 * x₂ t)
        (A 1 0 * x₁ t + A 1 1 * x₂ t)) t)
    (hz₂ : HasDerivAt (fun s ↦ A 1 0 * x₁ s + A 1 1 * x₂ s)
      ((reshuffleCoeffs A c).rhs2 (A 0 0 * x₁ t + A 0 1 * x₂ t)
        (A 1 0 * x₁ t + A 1 1 * x₂ t)) t) :
    HasDerivAt x₁ (c.rhs1 (x₁ t) (x₂ t)) t ∧ HasDerivAt x₂ (c.rhs2 (x₁ t) (x₂ t)) t := by
  constructor
  · have hcomb := ((hz₁.const_mul (A 1 1)).sub (hz₂.const_mul (A 0 1))).div_const A.det
    have hfun : (fun x ↦
        ((fun y ↦ A 1 1 * (A 0 0 * x₁ y + A 0 1 * x₂ y)) -
          fun y ↦ A 0 1 * (A 1 0 * x₁ y + A 1 1 * x₂ y)) x / A.det) = x₁ :=
      funext fun s ↦ linearReshuffle_inv_fst A hdet (x₁ s) (x₂ s)
    rw [hfun] at hcomb
    convert hcomb using 1
    rw [reshuffleCoeffs_rhs1 A hdet c, reshuffleCoeffs_rhs2 A hdet c]
    exact (linearReshuffle_inv_fst A hdet (c.rhs1 (x₁ t) (x₂ t)) (c.rhs2 (x₁ t) (x₂ t))).symm
  · have hcomb := ((hz₁.const_mul (-A 1 0)).add (hz₂.const_mul (A 0 0))).div_const A.det
    have hfun : (fun x ↦
        ((fun y ↦ -A 1 0 * (A 0 0 * x₁ y + A 0 1 * x₂ y)) +
          fun y ↦ A 0 0 * (A 1 0 * x₁ y + A 1 1 * x₂ y)) x / A.det) = x₂ :=
      funext fun s ↦ linearReshuffle_inv_snd A hdet (x₁ s) (x₂ s)
    rw [hfun] at hcomb
    convert hcomb using 1
    rw [reshuffleCoeffs_rhs1 A hdet c, reshuffleCoeffs_rhs2 A hdet c]
    exact (linearReshuffle_inv_snd A hdet (c.rhs1 (x₁ t) (x₂ t)) (c.rhs2 (x₁ t) (x₂ t))).symm

/-! ### 3. Remark 5.3 — Common-zero resultant condition -/

private lemma exists_sq_eq_complex (w : ℂ) : ∃ r : ℂ, r ^ 2 = w := by
  simpa [sq] using IsAlgClosed.exists_pow_nat_eq w (by norm_num : 0 < 2)

private lemma exists_quadratic_root_complex (a b c : ℂ) (ha : a ≠ 0) :
    ∃ r : ℂ, a * r ^ 2 + b * r + c = 0 := by
  obtain ⟨s, hs⟩ := exists_sq_eq_complex (b ^ 2 - 4 * a * c)
  refine ⟨(-b + s) / (2 * a), ?_⟩
  have h2a : (2 : ℂ) * a ≠ 0 := mul_ne_zero (by norm_num) ha
  field_simp [h2a]
  linear_combination hs

/-- Over $\mathbb{C}$, the Sylvester resultant of a 2D homogeneous quadratic system vanishes if and
only if its two right-hand side polynomials share a nontrivial common zero $(z_1, z_2) \neq (0, 0)$.
-/
theorem QuadSystemCoeffs.resultant_eq_zero_iff (c : QuadSystemCoeffs) :
    c.resultant = 0 ↔
      ∃ z₁ z₂ : ℂ, (z₁ ≠ 0 ∨ z₂ ≠ 0) ∧ c.rhs1 z₁ z₂ = 0 ∧ c.rhs2 z₁ z₂ = 0 := by
  constructor
  · intro hres
    simp only [QuadSystemCoeffs.resultant_def] at hres
    by_cases ha11 : c.a11 = 0
    · by_cases ha21 : c.a21 = 0
      · refine ⟨1, 0, Or.inl one_ne_zero, ?_, ?_⟩
        · simp [QuadSystemCoeffs.rhs1_def, ha11]
        · simp [QuadSystemCoeffs.rhs2_def, ha21]
      · have hzero :
            (c.a21 * c.a12) ^ 2 + c.a13 * c.a21 * (c.a13 * c.a22 - c.a12 * c.a23) = 0 := by
          rw [ha11] at hres
          linear_combination hres
        by_cases ha13 : c.a13 = 0
        · have ha12 : c.a12 = 0 := by
            have hsq : (c.a21 * c.a12) ^ 2 = 0 := by
              rw [ha13] at hzero
              simpa using hzero
            exact (mul_eq_zero.mp (sq_eq_zero_iff.mp hsq)).resolve_left ha21
          obtain ⟨r, hr⟩ := exists_quadratic_root_complex c.a21 c.a23 c.a22 ha21
          refine ⟨r, 1, Or.inr one_ne_zero, ?_, ?_⟩
          · simp [QuadSystemCoeffs.rhs1_def, ha11, ha12, ha13]
          · simp only [QuadSystemCoeffs.rhs2_def]
            linear_combination hr
        · refine ⟨-c.a12, c.a13, Or.inr ha13, ?_, ?_⟩
          · simp only [QuadSystemCoeffs.rhs1_def, ha11]
            ring
          · simp only [QuadSystemCoeffs.rhs2_def]
            have hfactor : c.a21 *
                (c.a21 * (-c.a12) ^ 2 + c.a22 * c.a13 ^ 2 + c.a23 * (-c.a12) * c.a13) = 0 := by
              linear_combination hzero
            exact (mul_eq_zero.mp hfactor).resolve_left ha21
    · set α := c.a11 * c.a22 - c.a21 * c.a12
      set β := c.a13 * c.a21 - c.a11 * c.a23
      by_cases hβ : β = 0
      · have hα : α = 0 := by
          have hsq : α ^ 2 = 0 := by
            rw [hβ] at hres
            simpa using hres
          exact sq_eq_zero_iff.mp hsq
        obtain ⟨r, hr⟩ := exists_quadratic_root_complex c.a11 c.a13 c.a12 ha11
        refine ⟨r, 1, Or.inr one_ne_zero, ?_, ?_⟩
        · simp only [QuadSystemCoeffs.rhs1_def]
          linear_combination hr
        · simp only [QuadSystemCoeffs.rhs2_def]
          have hmul : c.a11 * (c.a21 * r ^ 2 + c.a22 * 1 ^ 2 + c.a23 * r * 1) = 0 := by
            linear_combination c.a21 * hr + hα - r * hβ
          exact (mul_eq_zero.mp hmul).resolve_left ha11
      · refine ⟨α, β, Or.inr hβ, ?_, ?_⟩
        · simp only [QuadSystemCoeffs.rhs1_def]
          have hmul : c.a11 * (c.a11 * α ^ 2 + c.a12 * β ^ 2 + c.a13 * α * β) = 0 := by
            linear_combination (c.a11 ^ 2) * hres
          exact (mul_eq_zero.mp hmul).resolve_left ha11
        · simp only [QuadSystemCoeffs.rhs2_def]
          have hmul : c.a11 * (c.a21 * α ^ 2 + c.a22 * β ^ 2 + c.a23 * α * β) = 0 := by
            linear_combination (c.a11 * c.a21) * hres
          exact (mul_eq_zero.mp hmul).resolve_left ha11
  · rintro ⟨z₁, z₂, hne, h1, h2⟩
    simp only [QuadSystemCoeffs.rhs1_def] at h1
    simp only [QuadSystemCoeffs.rhs2_def] at h2
    simp only [QuadSystemCoeffs.resultant_def]
    have hsub1 : (c.a11 * c.a22 - c.a21 * c.a12) * z₂ ^ 2 +
        (c.a11 * c.a23 - c.a21 * c.a13) * z₁ * z₂ = 0 := by
      linear_combination c.a11 * h2 - c.a21 * h1
    have hsub2 : (c.a11 * c.a22 - c.a21 * c.a12) * z₁ ^ 2 +
        (c.a13 * c.a22 - c.a12 * c.a23) * z₁ * z₂ = 0 := by
      linear_combination c.a22 * h1 - c.a12 * h2
    have hprod : z₁ ^ 2 * z₂ ^ 2 *
        ((c.a11 * c.a22 - c.a21 * c.a12) ^ 2 +
          (c.a13 * c.a21 - c.a11 * c.a23) * (c.a13 * c.a22 - c.a12 * c.a23)) = 0 := by
      linear_combination
        (c.a11 * c.a22 - c.a21 * c.a12) * z₁ ^ 2 * hsub1 +
        (c.a13 * c.a21 - c.a11 * c.a23) * z₁ * z₂ * hsub2
    by_cases hz₁ : z₁ = 0
    · have hz₂ : z₂ ≠ 0 := hne.resolve_left (not_not.mpr hz₁)
      rw [hz₁] at h1 h2
      have ha12 : c.a12 = 0 := by
        have : c.a12 * z₂ ^ 2 = 0 := by linear_combination h1
        exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero 2 hz₂)
      have ha22 : c.a22 = 0 := by
        have : c.a22 * z₂ ^ 2 = 0 := by linear_combination h2
        exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero 2 hz₂)
      rw [ha12, ha22]
      ring
    · by_cases hz₂ : z₂ = 0
      · rw [hz₂] at h1 h2
        have ha11 : c.a11 = 0 := by
          have : c.a11 * z₁ ^ 2 = 0 := by linear_combination h1
          exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero 2 hz₁)
        have ha21 : c.a21 = 0 := by
          have : c.a21 * z₁ ^ 2 = 0 := by linear_combination h2
          exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero 2 hz₁)
        rw [ha11, ha21]
        ring
      · have hnz : z₁ ^ 2 * z₂ ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hz₁) (pow_ne_zero 2 hz₂)
        exact (mul_eq_zero.mp hprod).resolve_left hnz

/-- Every invertible linear reshuffle of the base quadratic family `quadCoeffBase a₂ b₂` satisfies
the Sylvester resultant constraint `resultant = 0`. -/
theorem reshuffleCoeffs_quadCoeffBase_resultant_eq_zero (a₂ b₂ : ℂ)
    (A : Matrix (Fin 2) (Fin 2) ℂ) (hdet : A.det ≠ 0) :
    (reshuffleCoeffs A (quadCoeffBase a₂ b₂)).resultant = 0 := by
  rw [QuadSystemCoeffs.resultant_eq_zero_iff]
  refine ⟨A 0 0 * 1 + A 0 1 * (-3), A 1 0 * 1 + A 1 1 * (-3), ?_, ?_, ?_⟩
  · by_contra hzero
    push Not at hzero
    have h1 : A 0 0 * 1 + A 0 1 * (-3) = 0 := hzero.1
    have h2 : A 1 0 * 1 + A 1 1 * (-3) = 0 := hzero.2
    have hx1 := linearReshuffle_inv_fst A hdet 1 (-3)
    rw [h1, h2] at hx1
    norm_num at hx1
  · rw [reshuffleCoeffs_rhs1 A hdet (quadCoeffBase a₂ b₂) 1 (-3)]
    have ⟨hr1, hr2⟩ := quadCoeffBase_common_zero a₂ b₂ 1 (-3) (by ring)
    rw [hr1, hr2]
    ring
  · rw [reshuffleCoeffs_rhs2 A hdet (quadCoeffBase a₂ b₂) 1 (-3)]
    have ⟨hr1, hr2⟩ := quadCoeffBase_common_zero a₂ b₂ 1 (-3) (by ring)
    rw [hr1, hr2]
    ring

/-- Any quadratic coefficient set with nonzero resultant cannot be obtained from `quadCoeffBase`
by any invertible linear reshuffle. -/
theorem not_exists_reshuffleCoeffs_quadCoeffBase_of_resultant_ne_zero {c : QuadSystemCoeffs}
    (hres : c.resultant ≠ 0) :
    ¬ ∃ (a₂ b₂ : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ),
      A.det ≠ 0 ∧ reshuffleCoeffs A (quadCoeffBase a₂ b₂) = c := by
  rintro ⟨a₂, b₂, A, hdet, hEq⟩
  apply hres
  rw [← hEq]
  exact reshuffleCoeffs_quadCoeffBase_resultant_eq_zero a₂ b₂ A hdet

/-- The diagonal quadratic system $\dot{z}_1 = z_1^2$, $\dot{z}_2 = z_2^2$ has nonzero resultant
and is therefore unreachable from `quadCoeffBase` via any invertible linear reshuffle. -/
theorem diagonalQuadCoeffs_not_reshuffle :
    ¬ ∃ (a₂ b₂ : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ),
      A.det ≠ 0 ∧ reshuffleCoeffs A (quadCoeffBase a₂ b₂) = diagonalQuadCoeffs := by
  apply not_exists_reshuffleCoeffs_quadCoeffBase_of_resultant_ne_zero
  rw [diagonalQuadCoeffs_resultant]
  exact one_ne_zero

/-! ### 4. Remarks 5-2 and 5-4 — Exponential time-change and isochrony -/

private lemma hasDerivAt_expTimeChange_aux {c : QuadSystemCoeffs} {a t : ℂ} {τ z₁ z₂ : ℂ → ℂ}
    (hτ : HasDerivAt τ (Complex.exp (a * t)) t)
    (hz₁ : HasDerivAt z₁ (c.rhs1 (z₁ (τ t)) (z₂ (τ t))) (τ t))
    (hz₂ : HasDerivAt z₂ (c.rhs2 (z₁ (τ t)) (z₂ (τ t))) (τ t)) :
    HasDerivAt (fun s ↦ Complex.exp (a * s) * z₁ (τ s))
      (a * (Complex.exp (a * t) * z₁ (τ t)) +
        c.rhs1 (Complex.exp (a * t) * z₁ (τ t)) (Complex.exp (a * t) * z₂ (τ t))) t ∧
      HasDerivAt (fun s ↦ Complex.exp (a * s) * z₂ (τ s))
        (a * (Complex.exp (a * t) * z₂ (τ t)) +
          c.rhs2 (Complex.exp (a * t) * z₁ (τ t)) (Complex.exp (a * t) * z₂ (τ t))) t := by
  have hexp : HasDerivAt (fun s : ℂ ↦ Complex.exp (a * s)) (Complex.exp (a * t) * a) t :=
    (Complex.hasDerivAt_exp (a * t)).comp t (by simpa using (hasDerivAt_id t).const_mul a)
  constructor
  · have hZ₁ : HasDerivAt (fun s ↦ Complex.exp (a * s) * z₁ (τ s))
        (Complex.exp (a * t) * a * z₁ (τ t) +
          Complex.exp (a * t) * (c.rhs1 (z₁ (τ t)) (z₂ (τ t)) * Complex.exp (a * t))) t :=
      hexp.mul (hz₁.comp t hτ)
    convert hZ₁ using 1
    rw [QuadSystemCoeffs.rhs1_mul]; ring
  · have hZ₂ : HasDerivAt (fun s ↦ Complex.exp (a * s) * z₂ (τ s))
        (Complex.exp (a * t) * a * z₂ (τ t) +
          Complex.exp (a * t) * (c.rhs2 (z₁ (τ t)) (z₂ (τ t)) * Complex.exp (a * t))) t :=
      hexp.mul (hz₂.comp t hτ)
    convert hZ₂ using 1
    rw [QuadSystemCoeffs.rhs2_mul]; ring

/-- Exact exponential time-change theorem with $\tau(t) = (e^{at} - 1) / a$ ($a \neq 0$): if
$(z_1, z_2)$ solves the homogeneous quadratic system with coefficients `c` at $\tau(t)$, then
$Z_n(t) = e^{at} z_n(\tau(t))$ solves $\dot{Z}_n = a Z_n + Q_n(Z_1, Z_2)$ at $t$. -/
theorem hasDerivAt_expTimeChange_sub {c : QuadSystemCoeffs} {a t : ℂ} (ha : a ≠ 0)
    {z₁ z₂ : ℂ → ℂ}
    (hz₁ : HasDerivAt z₁
      (c.rhs1 (z₁ ((Complex.exp (a * t) - 1) / a)) (z₂ ((Complex.exp (a * t) - 1) / a)))
      ((Complex.exp (a * t) - 1) / a))
    (hz₂ : HasDerivAt z₂
      (c.rhs2 (z₁ ((Complex.exp (a * t) - 1) / a)) (z₂ ((Complex.exp (a * t) - 1) / a)))
      ((Complex.exp (a * t) - 1) / a)) :
    let τ : ℂ → ℂ := fun s ↦ (Complex.exp (a * s) - 1) / a
    let Z₁ : ℂ → ℂ := fun s ↦ Complex.exp (a * s) * z₁ (τ s)
    let Z₂ : ℂ → ℂ := fun s ↦ Complex.exp (a * s) * z₂ (τ s)
    HasDerivAt Z₁ (a * Z₁ t + c.rhs1 (Z₁ t) (Z₂ t)) t ∧
      HasDerivAt Z₂ (a * Z₂ t + c.rhs2 (Z₁ t) (Z₂ t)) t := by
  have hexp : HasDerivAt (fun s : ℂ ↦ Complex.exp (a * s)) (Complex.exp (a * t) * a) t :=
    (Complex.hasDerivAt_exp (a * t)).comp t (by simpa using (hasDerivAt_id t).const_mul a)
  have hτ : HasDerivAt (fun s : ℂ ↦ (Complex.exp (a * s) - 1) / a) (Complex.exp (a * t)) t := by
    convert (hexp.sub_const 1).div_const a using 1
    field_simp [ha]
  exact hasDerivAt_expTimeChange_aux hτ hz₁ hz₂

/-- Exact exponential time-change theorem with $\tau(t) = e^{at} / a$ ($a \neq 0$): if $(z_1, z_2)$
solves the homogeneous quadratic system with coefficients `c` at $\tau(t)$, then
$Z_n(t) = e^{at} z_n(\tau(t))$ solves $\dot{Z}_n = a Z_n + Q_n(Z_1, Z_2)$ at $t$. -/
theorem hasDerivAt_expTimeChange {c : QuadSystemCoeffs} {a t : ℂ} (ha : a ≠ 0)
    {z₁ z₂ : ℂ → ℂ}
    (hz₁ : HasDerivAt z₁
      (c.rhs1 (z₁ (Complex.exp (a * t) / a)) (z₂ (Complex.exp (a * t) / a)))
      (Complex.exp (a * t) / a))
    (hz₂ : HasDerivAt z₂
      (c.rhs2 (z₁ (Complex.exp (a * t) / a)) (z₂ (Complex.exp (a * t) / a)))
      (Complex.exp (a * t) / a)) :
    let τ : ℂ → ℂ := fun s ↦ Complex.exp (a * s) / a
    let Z₁ : ℂ → ℂ := fun s ↦ Complex.exp (a * s) * z₁ (τ s)
    let Z₂ : ℂ → ℂ := fun s ↦ Complex.exp (a * s) * z₂ (τ s)
    HasDerivAt Z₁ (a * Z₁ t + c.rhs1 (Z₁ t) (Z₂ t)) t ∧
      HasDerivAt Z₂ (a * Z₂ t + c.rhs2 (Z₁ t) (Z₂ t)) t := by
  have hexp : HasDerivAt (fun s : ℂ ↦ Complex.exp (a * s)) (Complex.exp (a * t) * a) t :=
    (Complex.hasDerivAt_exp (a * t)).comp t (by simpa using (hasDerivAt_id t).const_mul a)
  have hτ : HasDerivAt (fun s : ℂ ↦ Complex.exp (a * s) / a) (Complex.exp (a * t)) t := by
    convert hexp.div_const a using 1
    field_simp [ha]
  exact hasDerivAt_expTimeChange_aux hτ hz₁ hz₂


/-- Non-coalescent counterexample to the printed substitution $\tau(t) = e^{at}$ without dividing
by $a$: for $a = 2$, $a_2 = -2 \neq 0$, $b_2 = 1 \neq 0$, the exact rational solution
$x_1(\tau) = \tau / 2 - 1 / (8 \tau)$, $x_2(\tau) = -3 \tau / 2 - 1 / (8 \tau)$ satisfies
$x_1(\tau) \neq x_2(\tau)$ and solves the base quadratic ODE for all $\tau \neq 0$, yet
$X_n(t) = e^{2 t} x_n(e^{2 t})$ violates $\dot{X}_n = 2 X_n + Q_n(X_1, X_2)$ at $t = 0$. -/
theorem printed_expTimeChange_counterexample :
    let a : ℂ := 2
    let c : QuadSystemCoeffs := quadCoeffBase (-2) 1
    let x₁ : ℂ → ℂ := fun τ ↦ τ / 2 - 1 / (8 * τ)
    let x₂ : ℂ → ℂ := fun τ ↦ -3 * τ / 2 - 1 / (8 * τ)
    let X₁ : ℂ → ℂ := fun t ↦ Complex.exp (a * t) * x₁ (Complex.exp (a * t))
    let X₂ : ℂ → ℂ := fun t ↦ Complex.exp (a * t) * x₂ (Complex.exp (a * t))
    (∀ τ : ℂ, τ ≠ 0 → x₁ τ ≠ x₂ τ ∧
      HasDerivAt x₁ (c.rhs1 (x₁ τ) (x₂ τ)) τ ∧ HasDerivAt x₂ (c.rhs2 (x₁ τ) (x₂ τ)) τ) ∧
    ¬ HasDerivAt X₁ (a * X₁ 0 + c.rhs1 (X₁ 0) (X₂ 0)) 0 ∧
    ¬ HasDerivAt X₂ (a * X₂ 0 + c.rhs2 (X₁ 0) (X₂ 0)) 0 := by
  dsimp only
  have hdx_inv : ∀ τ : ℂ, τ ≠ 0 → HasDerivAt (fun s : ℂ ↦ 1 / (8 * s)) (-1 / (8 * τ ^ 2)) τ := by
    intro τ hτ
    have h8τ : (8 : ℂ) * τ ≠ 0 := mul_ne_zero (by norm_num) hτ
    have h1 : HasDerivAt (fun s : ℂ ↦ 8 * s) 8 τ := by
      simpa using (hasDerivAt_id τ).const_mul (8 : ℂ)
    convert (hasDerivAt_const τ (1 : ℂ)).div h1 h8τ using 1
    field_simp [hτ]; ring
  have hx₁_d : ∀ τ : ℂ, τ ≠ 0 →
      HasDerivAt (fun s : ℂ ↦ s / 2 - 1 / (8 * s)) (1 / 2 + 1 / (8 * τ ^ 2)) τ := by
    intro τ hτ
    have hlin : HasDerivAt (fun s : ℂ ↦ s / 2) (1 / 2) τ := by
      simpa using (hasDerivAt_id τ).div_const (2 : ℂ)
    convert hlin.sub (hdx_inv τ hτ) using 1
    ring
  have hx₂_d : ∀ τ : ℂ, τ ≠ 0 →
      HasDerivAt (fun s : ℂ ↦ -3 * s / 2 - 1 / (8 * s)) (-3 / 2 + 1 / (8 * τ ^ 2)) τ := by
    intro τ hτ
    have hlin : HasDerivAt (fun s : ℂ ↦ -3 * s / 2) (-3 / 2) τ := by
      simpa [mul_div_assoc] using ((hasDerivAt_id τ).const_mul (-3 : ℂ)).div_const (2 : ℂ)
    convert hlin.sub (hdx_inv τ hτ) using 1
    ring
  have hexp4 : HasDerivAt (fun s : ℂ ↦ Complex.exp (4 * s)) 4 0 := by
    have hlin : HasDerivAt (fun s : ℂ ↦ 4 * s) 4 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul (4 : ℂ)
    convert hlin.cexp using 1
    simp
  refine ⟨?_, ?_, ?_⟩
  · intro τ hτ
    refine ⟨?_, ?_, ?_⟩
    · intro hEq
      apply hτ
      linear_combination (1 / 2 : ℂ) * hEq
    · convert hx₁_d τ hτ using 1
      rw [quadCoeffBase_rhs1]; field_simp [hτ]; ring
    · convert hx₂_d τ hτ using 1
      rw [quadCoeffBase_rhs2]; field_simp [hτ]; ring
  · intro hbad
    have hfn : (fun t : ℂ ↦ Complex.exp (2 * t) *
        (Complex.exp (2 * t) / 2 - 1 / (8 * Complex.exp (2 * t)))) =
        (fun t : ℂ ↦ (1 / 2 : ℂ) * Complex.exp (4 * t) - 1 / 8) := by
      ext t
      have he : Complex.exp (2 * t) ≠ 0 := Complex.exp_ne_zero _
      have hsq : Complex.exp (2 * t) * Complex.exp (2 * t) = Complex.exp (4 * t) := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [← hsq]
      field_simp [he]
    have hact : HasDerivAt (fun t : ℂ ↦ (1 / 2 : ℂ) * Complex.exp (4 * t) - 1 / 8) 2 0 := by
      convert (hexp4.const_mul (1 / 2 : ℂ)).sub_const (1 / 8 : ℂ) using 1
      norm_num
    rw [hfn] at hbad
    have heq := hact.unique hbad
    simp only [mul_zero, Complex.exp_zero, quadCoeffBase_rhs1] at heq
    norm_num at heq
  · intro hbad
    have hfn : (fun t : ℂ ↦ Complex.exp (2 * t) *
        (-3 * Complex.exp (2 * t) / 2 - 1 / (8 * Complex.exp (2 * t)))) =
        (fun t : ℂ ↦ (-3 / 2 : ℂ) * Complex.exp (4 * t) - 1 / 8) := by
      ext t
      have he : Complex.exp (2 * t) ≠ 0 := Complex.exp_ne_zero _
      have hsq : Complex.exp (2 * t) * Complex.exp (2 * t) = Complex.exp (4 * t) := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [← hsq]
      field_simp [he]
    have hact : HasDerivAt (fun t : ℂ ↦ (-3 / 2 : ℂ) * Complex.exp (4 * t) - 1 / 8) (-6) 0 := by
      convert (hexp4.const_mul (-3 / 2 : ℂ)).sub_const (1 / 8 : ℂ) using 1
      norm_num
    rw [hfn] at hbad
    have heq := hact.unique hbad
    simp only [mul_zero, Complex.exp_zero, quadCoeffBase_rhs2] at heq
    norm_num at heq

/-- Bridge to Case (i) quartic coefficients: along `quadCoeffBase a₂ b₂`, the functions
`y1Case1` and `y2Case1` satisfy the triangular Remark A.2-1 system. -/
theorem hasDerivAt_y1Case1_y2Case1_of_quadCoeffBase {a₂ b₂ : ℂ} {x₁ x₂ : ℝ → ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ ((quadCoeffBase a₂ b₂).rhs1 (x₁ t) (x₂ t)) t)
    (hx₂ : HasDerivAt x₂ ((quadCoeffBase a₂ b₂).rhs2 (x₁ t) (x₂ t)) t) :
    HasDerivAt (fun s ↦ y1Case1 (x₁ s) (x₂ s))
        (-(a₂ + 4 * b₂) * y1Case1 (x₁ t) (x₂ t) ^ 2) t ∧
      HasDerivAt (fun s ↦ y2Case1 (x₁ s) (x₂ s))
        (-2 * a₂ * y2Case1 (x₁ t) (x₂ t) * y1Case1 (x₁ t) (x₂ t) -
          3 * b₂ * y1Case1 (x₁ t) (x₂ t) ^ 3) t := by
  constructor
  · convert hasDerivAt_y1Case1 hx₁ hx₂ using 1
    rw [y1Case1_def, quadCoeffBase_rhs1, quadCoeffBase_rhs2]; ring
  · convert hasDerivAt_y2Case1 hx₁ hx₂ using 1
    rw [y1Case1_def, y2Case1_def, quadCoeffBase_rhs1, quadCoeffBase_rhs2]; ring

/-- For purely imaginary $a = i \omega$ ($\omega \in \mathbb{R} \setminus \{0\}$), the exponential
map $t \mapsto \exp(i \omega t)$ on $\mathbb{R}$ is periodic with period $T = 2 \pi / |\omega|$. -/
theorem periodic_exp_I_mul {ω : ℝ} (hω : ω ≠ 0) :
    Function.Periodic (fun t : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)))
      (2 * Real.pi / |ω|) := by
  intro t
  dsimp only
  have hmul : Complex.I * (ω : ℂ) * ((t + 2 * Real.pi / |ω| : ℝ) : ℂ) =
      Complex.I * (ω : ℂ) * (t : ℂ) +
        Complex.I * (ω : ℂ) * ((2 * Real.pi / |ω| : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hmul, Complex.exp_add]
  rcases lt_or_gt_of_ne hω with hneg | hpos
  · have habs : |ω| = -ω := abs_of_neg hneg
    have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
    have hexp : Complex.I * (ω : ℂ) * ((2 * Real.pi / |ω| : ℝ) : ℂ) =
        -(2 * Real.pi * Complex.I) := by
      rw [habs]
      push_cast
      field_simp [hωc]
    rw [hexp, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, mul_one]
  · have habs : |ω| = ω := abs_of_pos hpos
    have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
    have hexp : Complex.I * (ω : ℂ) * ((2 * Real.pi / |ω| : ℝ) : ℂ) =
        2 * Real.pi * Complex.I := by
      rw [habs]
      push_cast
      field_simp [hωc]
    rw [hexp, Complex.exp_two_pi_mul_I, mul_one]

/-- For purely imaginary $a = i \omega$ ($\omega \in \mathbb{R} \setminus \{0\}$), the shifted
exponential time variable $\tau(t) = (e^{i \omega t} - 1) / (i \omega)$ on $\mathbb{R}$ is periodic
with period $T = 2 \pi / |\omega|$. -/
theorem periodic_tau_I_mul {ω : ℝ} (hω : ω ≠ 0) :
    Function.Periodic
      (fun t : ℝ ↦ (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) - 1) / (Complex.I * (ω : ℂ)))
      (2 * Real.pi / |ω|) := by
  intro t
  dsimp only
  have hper := periodic_exp_I_mul hω t
  dsimp only at hper
  rw [hper]

/-- Single-valued isochrony for purely imaginary $a = i \omega$ ($\omega \neq 0$): for any function
$z : \mathbb{C} \to \mathbb{C}$, the transformed trajectory
$Z(t) = e^{i \omega t} z((e^{i \omega t} - 1) / (i \omega))$ on $\mathbb{R}$ is periodic with
period $T = 2 \pi / |\omega|$. -/
theorem periodic_expTimeChange_I_mul {ω : ℝ} (hω : ω ≠ 0) (z : ℂ → ℂ) :
    Function.Periodic
      (fun t : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        z ((Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) - 1) / (Complex.I * (ω : ℂ))))
      (2 * Real.pi / |ω|) := by
  intro t
  dsimp only
  have hper := periodic_exp_I_mul hω t
  dsimp only at hper
  rw [hper]

private lemma two_pi_div_norm_I_mul (ω : ℝ) :
    2 * Real.pi / ‖Complex.I * (ω : ℂ)‖ = 2 * Real.pi / |ω| := by
  simp [Complex.norm_real]

/-- Multi-sheeted isochrony: if a trajectory $Z : \mathbb{R} \to \mathbb{C}$ is periodic after
$m$ loops of the fundamental period $T = 2 \pi / |\omega|$ (or equivalently, if $Z$ is
$T$-periodic, then it is $(m \cdot T)$-periodic), its period equals $m \cdot (2 \pi / \|i \omega\|)$
for any $m \in \mathbb{N}$. -/
theorem periodic_nat_mul_two_pi_div_norm {ω : ℝ} (hω : ω ≠ 0) (z : ℂ → ℂ) (m : ℕ) :
    Function.Periodic
      (fun t : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        z ((Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) - 1) / (Complex.I * (ω : ℂ))))
      ((m : ℝ) * (2 * Real.pi / ‖Complex.I * (ω : ℂ)‖)) := by
  rw [two_pi_div_norm_I_mul]
  exact (periodic_expTimeChange_I_mul hω z).nat_mul m


end Papers.arxiv_1904_00496

end


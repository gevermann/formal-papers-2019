module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kouta Sekine, Kazuaki Tanaka, Shin'ichi
   Oishi, "Inverse norm estimation of perturbed Laplace operators and corresponding eigenvalue
   problems", arXiv:1910.02200, https://arxiv.org/abs/1910.02200, DOI:
   https://doi.org/10.1016/j.camwa.2021.12.002. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1910_02200.EigenvalueNorm
public import Papers.arxiv_1910_02200.LowerBound
public import PaperLib.Analysis.Sobolev.DirichletProduct
public import PaperLib.Analysis.Approximation.LegendreProjection

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Section 4: Lotka–Volterra System with Diffusion and Inverse Norm Certification

Formalizes Section 4 of Sekine, Tanaka, and Oishi (`arXiv:1910.02200`, 2021-03-30 revision):

* **Poincaré constant on `\Omega = (0, 1)^2`**: defines `unitSquarePoincareConst := 1 / (√2 * π)`,
  verifies the enclosure `0.2250 < unitSquarePoincareConst < 0.2251`, and specializes the sharp
  product Poincaré inequality on `(H^1_0((0, 1)^2))^2`.
* **1D Legendre modal basis `\psi_i`**: defines `lotkaLegendreModal1D`, proves homogeneous
  Dirichlet boundary values at `0` and `1`, proves the Sturm–Liouville derivative identity
  `\psi_{i+1}'(x) = -P_{i+1}(2x - 1)` via `Polynomial.legendre_ode`, and establishes exact
  `H^1_0(0, 1)`-orthogonality `∫_0^1 \psi_{i+1}'(x) \psi_{j+1}'(x) dx = δ_{ij} / (2i + 3)`.
* **Lotka–Volterra system and Fréchet derivative operator `Q(\hat{u}, \hat{v})`**: defines the
  nonlinear reaction map `lotkaVolterraRHS`, its exact Fréchet derivative, the `2 × 2` matrix
  multiplier `lotkaVolterraFrechetMatrix` and bounded `L^2` operator `lotkaVolterraFrechetOp`,
  and explicit norm bounds on `Q` and `Q + Q^*` from `L^\infty` bounds on `\hat{u}, \hat{v}`.
* **Certified inverse norm bound `‖L^{-1}‖ ≤ 0.4131` and non-degenerate witness**: proves
  `lotkaVolterra_inverse_norm_le_of_lowerBound` from a certified lower bound
  `5.86169132 ≤ c ≤ \lambda_{\min}'` (matching Table 2 for `N = 80, 100`), and constructs an
  unconditional non-degenerate witness `lotkaVolterra_concrete_nondeg_witness` on `(0, 1)^2`.

## Main declarations

* `Papers.arxiv_1910_02200.unitSquarePoincareConst`,
  `Papers.arxiv_1910_02200.unitSquarePoincareConst_pos`,
  `Papers.arxiv_1910_02200.unitSquarePoincareConst_bound`,
  `Papers.arxiv_1910_02200.norm_dirichletProdValueL_unitSquare_poincare`.
* `Papers.arxiv_1910_02200.lotkaLegendreModal1D`,
  `Papers.arxiv_1910_02200.lotkaLegendreModal1D_zero`,
  `Papers.arxiv_1910_02200.lotkaLegendreModal1D_one`,
  `Papers.arxiv_1910_02200.hasDerivAt_lotkaLegendreModal1D`,
  `Papers.arxiv_1910_02200.deriv_lotkaLegendreModal1D`,
  `Papers.arxiv_1910_02200.integral_deriv_lotkaLegendreModal1D_mul`.
* `Papers.arxiv_1910_02200.lotkaVolterraRHS`,
  `Papers.arxiv_1910_02200.hasFDerivAt_lotkaVolterraRHS`,
  `Papers.arxiv_1910_02200.lotkaVolterraFrechetMatrix`,
  `Papers.arxiv_1910_02200.memLp_lotkaVolterraFrechetMatrix`,
  `Papers.arxiv_1910_02200.lotkaVolterraFrechetOp`,
  `Papers.arxiv_1910_02200.adjoint_lotkaVolterraFrechetOp`,
  `Papers.arxiv_1910_02200.norm_lotkaVolterraFrechetOp_bound`,
  `Papers.arxiv_1910_02200.symm_lotkaVolterraFrechetOp_bound`.
* `Papers.arxiv_1910_02200.lotkaVolterra_inverse_norm_le_of_lowerBound`,
  `Papers.arxiv_1910_02200.lotkaVolterra_concrete_nondeg_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1910.02200`, 2021-03-30 revision), Section 4 (lines 667–797):
* Poincaré constant `C_p = 1 / (\sqrt{2} \pi) \approx 0.2251` on `\Omega = (0, 1)^2` (line 737):
  `unitSquarePoincareConst`, `unitSquarePoincareConst_bound`,
  `norm_dirichletProdValueL_unitSquare_poincare`.
* 1D Legendre modal basis `\psi_i` (lines 686–690): `lotkaLegendreModal1D`,
  `lotkaLegendreModal1D_zero`, `lotkaLegendreModal1D_one`, `deriv_lotkaLegendreModal1D`,
  `integral_deriv_lotkaLegendreModal1D_mul`.
* Lotka–Volterra boundary value problem (22) and Fréchet derivative `L = A - Q` (equation (23),
  lines 669–722): `lotkaVolterraRHS`, `lotkaVolterraFrechetMatrix`, `lotkaVolterraFrechetOp`,
  `adjoint_lotkaVolterraFrechetOp`, `symm_lotkaVolterraFrechetOp_bound`.
* Table 2 (lines 780–796) inverse norm bound `‖L^{-1}‖ ≤ 0.4131`:
  `lotkaVolterra_inverse_norm_le_of_lowerBound`, `lotkaVolterra_concrete_nondeg_witness`.
-/

public section

noncomputable section

namespace Papers.arxiv_1910_02200

open Filter MeasureTheory Polynomial Set Topology
open scoped ENNReal InnerProductSpace NNReal Real

/-! ### 1. Poincaré Constant on `\Omega = (0, 1)^2` -/

section UnitSquarePoincare

/-- Sharp Poincaré constant `C_p = 1 / (\sqrt{2} \pi)` on the unit square `\Omega = (0, 1)^2`
(`main.tex` line 737). -/
def unitSquarePoincareConst : ℝ :=
  1 / (Real.sqrt 2 * Real.pi)

theorem unitSquarePoincareConst_pos : 0 < unitSquarePoincareConst := by
  unfold unitSquarePoincareConst
  positivity

/-- Numerical enclosure `0.2250 < C_p < 0.2251` for `C_p = 1 / (\sqrt{2} \pi)`. -/
theorem unitSquarePoincareConst_bound :
    0.2250 < unitSquarePoincareConst ∧ unitSquarePoincareConst < 0.2251 := by
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hsqrt_lo : (1.4142 : ℝ) < Real.sqrt 2 :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsqrt_hi : Real.sqrt 2 < (1.4143 : ℝ) := by
    rw [show (1.4143 : ℝ) = Real.sqrt (1.4143 ^ 2) from
      (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hprod_pos : 0 < Real.sqrt 2 * Real.pi := by positivity
  have hprod_lo : (4.4427093 : ℝ) < Real.sqrt 2 * Real.pi := by nlinarith
  have hprod_hi : Real.sqrt 2 * Real.pi < (4.44316488 : ℝ) := by nlinarith
  unfold unitSquarePoincareConst
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ hprod_pos]
    linarith
  · rw [div_lt_iff₀ hprod_pos]
    linarith

/-- Sharp Poincaré inequality `‖J u‖_{L^2((0,1)^2)^2} ≤ unitSquarePoincareConst * ‖u‖` on
`V = (H^1_0((0, 1)^2))^2`. -/
theorem norm_dirichletProdValueL_unitSquare_poincare
    (u : Sobolev.DirichletProdSpace Sobolev.unitSquare_isBounded 2) :
    ‖Sobolev.dirichletProdValueL Sobolev.unitSquare_isBounded 2 u‖ ≤
      unitSquarePoincareConst * ‖u‖ :=
  Sobolev.norm_dirichletProdValueL_unitSquare_le 2 u

/-- Operator-norm bound `‖J‖_{ℬ(V, X)} ≤ unitSquarePoincareConst` on `\Omega = (0, 1)^2`. -/
theorem norm_dirichletProdValueL_unitSquare_opNorm_poincare :
    ‖Sobolev.dirichletProdValueL Sobolev.unitSquare_isBounded 2‖ ≤
      unitSquarePoincareConst :=
  Sobolev.norm_dirichletProdValueL_unitSquare_opNorm_le 2

end UnitSquarePoincare

/-! ### 2. 1D Legendre Modal Basis `\psi_i` -/

section LegendreModalBasis

/-- 1D Legendre modal basis function `\psi_{i+1}(x)` on `[0, 1]` (`main.tex` line 688),
indexed by `i : ℕ` corresponding to degree `i + 1 ≥ 1`:
`\psi_{i+1}(x) = \frac{1}{(i+1)(i+2)} x(1-x) \frac{d}{dx}[P_{i+1}(2x-1)]`. -/
def lotkaLegendreModal1D (i : ℕ) (x : ℝ) : ℝ :=
  (1 / (((i + 1 : ℕ) : ℝ) * ((i + 2 : ℕ) : ℝ))) * x * (1 - x) *
    (2 * (Polynomial.derivative (Polynomial.legendre (i + 1))).eval (2 * x - 1))

@[simp]
theorem lotkaLegendreModal1D_zero (i : ℕ) : lotkaLegendreModal1D i 0 = 0 := by
  simp [lotkaLegendreModal1D]

@[simp]
theorem lotkaLegendreModal1D_one (i : ℕ) : lotkaLegendreModal1D i 1 = 0 := by
  simp [lotkaLegendreModal1D]

/-- Exact derivative of `\psi_{i+1}` via the Legendre Sturm–Liouville ODE:
`\psi_{i+1}'(x) = -P_{i+1}(2x - 1)`. -/
theorem hasDerivAt_lotkaLegendreModal1D (i : ℕ) (x : ℝ) :
    HasDerivAt (lotkaLegendreModal1D i)
      (-(Polynomial.legendre (i + 1)).eval (2 * x - 1)) x := by
  set n : ℕ := i + 1
  set c : ℝ := 1 / ((n : ℝ) * ((i + 2 : ℕ) : ℝ))
  have hlin : HasDerivAt (fun y : ℝ ↦ 2 * y - 1) 2 x := by
    simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).sub_const (1 : ℝ)
  have hdP1 :
      HasDerivAt (fun y : ℝ ↦ (Polynomial.derivative (Polynomial.legendre n)).eval (2 * y - 1))
        ((Polynomial.derivative (Polynomial.derivative (Polynomial.legendre n))).eval
          (2 * x - 1) * 2) x := by
    simpa [Function.comp_def] using
      ((Polynomial.derivative (Polynomial.legendre n)).hasDerivAt (2 * x - 1)).comp x hlin
  have hfac1 : HasDerivAt (fun y : ℝ ↦ c * y * (1 - y))
      ((c * 1) * (1 - x) + c * x * (0 - 1)) x :=
    ((hasDerivAt_id x).const_mul c).mul ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x))
  have hfac2 :
      HasDerivAt
        (fun y : ℝ ↦ 2 * (Polynomial.derivative (Polynomial.legendre n)).eval (2 * y - 1))
        (2 * ((Polynomial.derivative (Polynomial.derivative (Polynomial.legendre n))).eval
          (2 * x - 1) * 2)) x :=
    hdP1.const_mul (2 : ℝ)
  have hprod := hfac1.mul hfac2
  have hode_eval := congrArg (Polynomial.eval (2 * x - 1)) (Polynomial.legendre_ode n)
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_one,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Function.iterate_succ_apply',
    Function.iterate_zero_apply, Polynomial.eval_zero] at hode_eval
  have hn_cast : ((n : ℝ) + 1) = ((i + 2 : ℕ) : ℝ) := by
    dsimp [n]
    push_cast
    ring
  rw [hn_cast] at hode_eval
  have hn_ne : (n : ℝ) ≠ 0 := by dsimp [n]; positivity
  have hi2_ne : ((i + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  refine hprod.congr_deriv ?_
  dsimp [c]
  field_simp [hn_ne, hi2_ne]
  have hx2 : x * 2 - 1 = 2 * x - 1 := by ring
  simp only [hx2]
  linear_combination hode_eval

/-- Pointwise `deriv` formula `deriv (lotkaLegendreModal1D i) x = -P_{i+1}(2x - 1)`. -/
theorem deriv_lotkaLegendreModal1D (i : ℕ) (x : ℝ) :
    deriv (lotkaLegendreModal1D i) x = -(Polynomial.legendre (i + 1)).eval (2 * x - 1) :=
  (hasDerivAt_lotkaLegendreModal1D i x).deriv

/-- `H^1_0(0, 1)`-orthogonality of the 1D Legendre modal basis:
`∫_0^1 \psi_{i+1}'(x) \psi_{j+1}'(x) dx = δ_{ij} / (2(i+1) + 1)`. -/
theorem integral_deriv_lotkaLegendreModal1D_mul (i j : ℕ) :
    ∫ x in (0 : ℝ)..1,
      deriv (lotkaLegendreModal1D i) x * deriv (lotkaLegendreModal1D j) x =
      if i = j then 1 / (2 * ((i + 1 : ℕ) : ℝ) + 1) else 0 := by
  have hfn :
      (fun x : ℝ ↦ deriv (lotkaLegendreModal1D i) x * deriv (lotkaLegendreModal1D j) x) =
        fun x : ℝ ↦
          (Polynomial.legendre (i + 1)).eval (2 * x - 1) *
            (Polynomial.legendre (j + 1)).eval (2 * x - 1) := by
    ext x
    rw [deriv_lotkaLegendreModal1D, deriv_lotkaLegendreModal1D, neg_mul_neg]
  rw [hfn]
  have hsub := intervalIntegral.integral_comp_mul_sub
    (f := fun t : ℝ ↦
      (Polynomial.legendre (i + 1)).eval t * (Polynomial.legendre (j + 1)).eval t)
    (a := (0 : ℝ)) (b := 1) (c := (2 : ℝ)) (d := 1) (by norm_num)
  rw [show (2 : ℝ) * 0 - 1 = -1 by norm_num,
    show (2 : ℝ) * 1 - 1 = 1 by norm_num, smul_eq_mul,
    Polynomial.integral_legendre_mul_legendre (i + 1) (j + 1)] at hsub
  have hmul :
      ∫ x in (0 : ℝ)..1,
        (Polynomial.legendre (i + 1)).eval (2 * x - 1) *
          (Polynomial.legendre (j + 1)).eval (2 * x - 1) =
        (1 / 2 : ℝ) *
          (if i + 1 = j + 1 then 2 / (2 * ((i + 1 : ℕ) : ℝ) + 1) else 0) := by
    linarith
  rw [hmul]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have hden : 2 * ((i + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hden]
  · have hij' : i + 1 ≠ j + 1 := Nat.succ_ne_succ_iff.mpr hij
    simp [hij]

end LegendreModalBasis

/-! ### 3. Lotka–Volterra System and Fréchet Derivative Multiplier `Q(\hat{u}, \hat{v})` -/

section LotkaVolterraOperator

/-- Nonlinear reaction right-hand side of the diffusive Lotka–Volterra system (equation (22),
`main.tex` lines 672–673): `F(u, v) = (6u - u^2 + 2uv, 4v + 4uv - v^2)`. -/
def lotkaVolterraRHS (u v : ℝ) : ℝ × ℝ :=
  (6 * u - u ^ 2 + 2 * u * v, 4 * v + 4 * u * v - v ^ 2)

/-- Exact Fréchet derivative of `lotkaVolterraRHS` at `(uhat, vhat)` (equation (23)). -/
theorem hasFDerivAt_lotkaVolterraRHS (uhat vhat : ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ lotkaVolterraRHS p.1 p.2)
      (((6 - 2 * uhat + 2 * vhat) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (2 * uhat) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((4 * vhat) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (4 + 4 * uhat - 2 * vhat) • ContinuousLinearMap.snd ℝ ℝ ℝ))
      (uhat, vhat) := by
  have hf1 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (uhat, vhat) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have hf2 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (uhat, vhat) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  let df1 : ℝ × ℝ →L[ℝ] ℝ :=
    (6 - 2 * uhat + 2 * vhat) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (2 * uhat) • ContinuousLinearMap.snd ℝ ℝ ℝ
  let df2 : ℝ × ℝ →L[ℝ] ℝ :=
    (4 * vhat) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (4 + 4 * uhat - 2 * vhat) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hc1 : HasFDerivAt (fun p : ℝ × ℝ ↦ 6 * p.1 - p.1 ^ 2 + 2 * p.1 * p.2) df1 (uhat, vhat) := by
    have h := ((hf1.const_mul (6 : ℝ)).sub (hf1.pow 2)).add
      ((hf1.const_mul (2 : ℝ)).mul hf2)
    refine h.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
    simp [df1]
    ring
  have hc2 : HasFDerivAt (fun p : ℝ × ℝ ↦ 4 * p.2 + 4 * p.1 * p.2 - p.2 ^ 2) df2 (uhat, vhat) := by
    have h := ((hf2.const_mul (4 : ℝ)).add ((hf1.const_mul (4 : ℝ)).mul hf2)).sub
      (hf2.pow 2)
    refine h.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
    simp [df2]
    ring
  exact hc1.prodMk hc2

/-- Pointwise `2 × 2` Fréchet derivative matrix `Q(\hat{u}, \hat{v})` (equation (23),
`main.tex` lines 714–721):
`[[6 - 2\hat{u} + 2\hat{v}, 2\hat{u}], [4\hat{v}, 4 + 4\hat{u} - 2\hat{v}]]`. -/
@[expose]
def lotkaVolterraFrechetMatrix
    (uhat vhat : EuclideanSpace ℝ (Fin 2) → ℝ) :
    Fin 2 → Fin 2 → (EuclideanSpace ℝ (Fin 2) → ℝ)
  | 0, 0 => fun x ↦ 6 - 2 * uhat x + 2 * vhat x
  | 0, 1 => fun x ↦ 2 * uhat x
  | 1, 0 => fun x ↦ 4 * vhat x
  | 1, 1 => fun x ↦ 4 + 4 * uhat x - 2 * vhat x

@[simp]
theorem lotkaVolterraFrechetMatrix_zero_zero
    (uhat vhat : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    lotkaVolterraFrechetMatrix uhat vhat 0 0 x = 6 - 2 * uhat x + 2 * vhat x := rfl

@[simp]
theorem lotkaVolterraFrechetMatrix_zero_one
    (uhat vhat : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    lotkaVolterraFrechetMatrix uhat vhat 0 1 x = 2 * uhat x := rfl

@[simp]
theorem lotkaVolterraFrechetMatrix_one_zero
    (uhat vhat : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    lotkaVolterraFrechetMatrix uhat vhat 1 0 x = 4 * vhat x := rfl

@[simp]
theorem lotkaVolterraFrechetMatrix_one_one
    (uhat vhat : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    lotkaVolterraFrechetMatrix uhat vhat 1 1 x = 4 + 4 * uhat x - 2 * vhat x := rfl

/-- If `\hat{u}, \hat{v} \in L^\infty((0, 1)^2)`, then every entry of
`lotkaVolterraFrechetMatrix uhat vhat` belongs to `L^\infty((0, 1)^2)`. -/
theorem memLp_lotkaVolterraFrechetMatrix
    {uhat vhat : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : MemLp uhat ⊤
      (volume.restrict (Sobolev.unitSquare : Set (EuclideanSpace ℝ (Fin 2)))))
    (hv : MemLp vhat ⊤
      (volume.restrict (Sobolev.unitSquare : Set (EuclideanSpace ℝ (Fin 2)))))
    (i j : Fin 2) :
    MemLp (lotkaVolterraFrechetMatrix uhat vhat i j) ⊤
      (volume.restrict (Sobolev.unitSquare : Set (EuclideanSpace ℝ (Fin 2)))) := by
  fin_cases i <;> fin_cases j
  · exact ((memLp_top_const (6 : ℝ)).sub (hu.const_mul 2)).add (hv.const_mul 2)
  · exact hu.const_mul 2
  · exact hv.const_mul 4
  · exact ((memLp_top_const (4 : ℝ)).add (hu.const_mul 4)).sub (hv.const_mul 2)

/-- Bounded `L^2((0, 1)^2)^2` Fréchet derivative operator `Q(\hat{u}, \hat{v})`
(equation (23)). -/
def lotkaVolterraFrechetOp
    (uhat vhat : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hu : MemLp uhat ⊤
      (volume.restrict (Sobolev.unitSquare : Set (EuclideanSpace ℝ (Fin 2)))))
    (hv : MemLp vhat ⊤
      (volume.restrict (Sobolev.unitSquare : Set (EuclideanSpace ℝ (Fin 2))))) :
    Sobolev.L2ProdSpace Sobolev.unitSquare 2 →L[ℝ]
      Sobolev.L2ProdSpace Sobolev.unitSquare 2 :=
  Sobolev.l2MatrixMulOp (lotkaVolterraFrechetMatrix uhat vhat)
    (memLp_lotkaVolterraFrechetMatrix hu hv)

/-- Hilbert-space adjoint `Q(\hat{u}, \hat{v})^*` as transpose matrix multiplication on
`(L^2((0, 1)^2))^2`. -/
theorem adjoint_lotkaVolterraFrechetOp
    (uhat vhat : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hu : MemLp uhat ⊤
      (volume.restrict (Sobolev.unitSquare : Set (EuclideanSpace ℝ (Fin 2)))))
    (hv : MemLp vhat ⊤
      (volume.restrict (Sobolev.unitSquare : Set (EuclideanSpace ℝ (Fin 2))))) :
    (lotkaVolterraFrechetOp uhat vhat hu hv).adjoint =
      Sobolev.l2MatrixMulOp (fun i j ↦ lotkaVolterraFrechetMatrix uhat vhat j i)
        (fun i j ↦ memLp_lotkaVolterraFrechetMatrix hu hv j i) :=
  Sobolev.adjoint_l2MatrixMulOp _ _

private lemma lotkaVolterraFrechetOp_add_adjoint
    {uhat vhat : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : MemLp uhat ⊤
      (volume.restrict (Sobolev.unitSquare : Set (EuclideanSpace ℝ (Fin 2)))))
    (hv : MemLp vhat ⊤
      (volume.restrict (Sobolev.unitSquare : Set (EuclideanSpace ℝ (Fin 2))))) :
    lotkaVolterraFrechetOp uhat vhat hu hv +
        (lotkaVolterraFrechetOp uhat vhat hu hv).adjoint =
      Sobolev.l2MatrixMulOp
        (fun i j x ↦ lotkaVolterraFrechetMatrix uhat vhat i j x +
          lotkaVolterraFrechetMatrix uhat vhat j i x)
        (fun i j ↦ (memLp_lotkaVolterraFrechetMatrix hu hv i j).add
          (memLp_lotkaVolterraFrechetMatrix hu hv j i)) := by
  rw [adjoint_lotkaVolterraFrechetOp]
  unfold lotkaVolterraFrechetOp
  refine ContinuousLinearMap.ext fun w ↦ PiLp.ext fun i ↦ ?_
  simp only [add_apply, PiLp.add_apply, Sobolev.l2MatrixMulOp_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have htoLp :
      ((memLp_lotkaVolterraFrechetMatrix hu hv i j).add
          (memLp_lotkaVolterraFrechetMatrix hu hv j i)).toLp
        (fun x ↦ lotkaVolterraFrechetMatrix uhat vhat i j x +
          lotkaVolterraFrechetMatrix uhat vhat j i x) =
        (memLp_lotkaVolterraFrechetMatrix hu hv i j).toLp
            (lotkaVolterraFrechetMatrix uhat vhat i j) +
          (memLp_lotkaVolterraFrechetMatrix hu hv j i).toLp
            (lotkaVolterraFrechetMatrix uhat vhat j i) := by
    ext1
    filter_upwards
      [((memLp_lotkaVolterraFrechetMatrix hu hv i j).add
          (memLp_lotkaVolterraFrechetMatrix hu hv j i)).coeFn_toLp,
        Lp.coeFn_add ((memLp_lotkaVolterraFrechetMatrix hu hv i j).toLp _)
          ((memLp_lotkaVolterraFrechetMatrix hu hv j i).toLp _),
        (memLp_lotkaVolterraFrechetMatrix hu hv i j).coeFn_toLp,
        (memLp_lotkaVolterraFrechetMatrix hu hv j i).coeFn_toLp] with x h1 h2 h3 h4
    rw [h2, Pi.add_apply, h3, h4]
    exact h1
  rw [htoLp]
  ext1
  let f := (memLp_lotkaVolterraFrechetMatrix hu hv i j).toLp
    (lotkaVolterraFrechetMatrix uhat vhat i j)
  let g := (memLp_lotkaVolterraFrechetMatrix hu hv j i).toLp
    (lotkaVolterraFrechetMatrix uhat vhat j i)
  filter_upwards [Lp.coeFn_add (f • w.ofLp j) (g • w.ofLp j),
    Lp.coeFn_lpSMul (r := 2) f (w.ofLp j),
    Lp.coeFn_lpSMul (r := 2) g (w.ofLp j),
    Lp.coeFn_lpSMul (r := 2) (f + g) (w.ofLp j),
    Lp.coeFn_add f g] with x h1 h2 h3 h4 h5
  rw [h1, Pi.add_apply, h2, h3, h4]
  simp only [Pi.smul_apply', h5, Pi.add_apply, smul_eq_mul]
  ring

private lemma neZero_volume_unitSquare :
    NeZero (volume.restrict (Sobolev.unitSquare : Set (EuclideanSpace ℝ (Fin 2)))) := by
  refine ⟨fun h0 ↦ ?_⟩
  have hpos := Sobolev.unitSquare.isOpen.measure_pos volume Sobolev.unitSquare_nonempty
  rw [Measure.restrict_eq_zero] at h0
  exact hpos.ne' h0

private lemma eLpNorm_top_toReal_affine_le
    {uhat vhat : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : MemLp uhat ⊤
      (volume.restrict (Sobolev.unitSquare : Set (EuclideanSpace ℝ (Fin 2)))))
    (hv : MemLp vhat ⊤
      (volume.restrict (Sobolev.unitSquare : Set (EuclideanSpace ℝ (Fin 2)))))
    (c₀ c₁ c₂ : ℝ) :
    (eLpNorm (fun x ↦ c₀ + c₁ * uhat x + c₂ * vhat x) ⊤
      (volume.restrict (Sobolev.unitSquare : Set (EuclideanSpace ℝ (Fin 2))))).toReal ≤
      |c₀| + |c₁| *
        (eLpNorm uhat ⊤
          (volume.restrict (Sobolev.unitSquare : Set (EuclideanSpace ℝ (Fin 2))))).toReal +
      |c₂| *
        (eLpNorm vhat ⊤
          (volume.restrict (Sobolev.unitSquare : Set (EuclideanSpace ℝ (Fin 2))))).toReal := by
  let μ := volume.restrict (Sobolev.unitSquare : Set (EuclideanSpace ℝ (Fin 2)))
  have : NeZero μ := neZero_volume_unitSquare
  have h0 : MemLp (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c₀) ⊤ μ := memLp_top_const c₀
  have h1 : MemLp (c₁ • uhat) ⊤ μ := hu.const_smul c₁
  have h2 : MemLp (c₂ • vhat) ⊤ μ := hv.const_smul c₂
  have hsum :
      eLpNorm ((fun _ ↦ c₀) + c₁ • uhat + c₂ • vhat) ⊤ μ ≤
        eLpNorm (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c₀) ⊤ μ +
          eLpNorm (c₁ • uhat) ⊤ μ + eLpNorm (c₂ • vhat) ⊤ μ := by
    refine (eLpNorm_add_le le_top).trans ?_
    gcongr
    exact eLpNorm_add_le le_top
  have hfin :
      eLpNorm (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c₀) ⊤ μ +
        eLpNorm (c₁ • uhat) ⊤ μ + eLpNorm (c₂ • vhat) ⊤ μ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨h0.eLpNorm_lt_top.ne, h1.eLpNorm_lt_top.ne⟩,
      h2.eLpNorm_lt_top.ne⟩
  have htoReal := ENNReal.toReal_mono hfin hsum
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨h0.eLpNorm_lt_top.ne, h1.eLpNorm_lt_top.ne⟩)
    h2.eLpNorm_lt_top.ne, ENNReal.toReal_add h0.eLpNorm_lt_top.ne h1.eLpNorm_lt_top.ne,
    eLpNorm_const c₀ (by norm_num) (NeZero.ne μ), eLpNorm_const_smul, eLpNorm_const_smul]
    at htoReal
  simp only [ENNReal.toReal_top, div_zero, ENNReal.rpow_zero, mul_one, ENNReal.toReal_mul,
    Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] at htoReal
  exact htoReal

/-- Explicit Frobenius-type upper bound on `‖Q(\hat{u}, \hat{v})‖_{ℬ(X)}` from `L^\infty`
bounds `‖\hat{u}‖_{L^\infty} ≤ M_u` and `‖\hat{v}‖_{L^\infty} ≤ M_v`. -/
theorem norm_lotkaVolterraFrechetOp_bound
    {uhat vhat : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : MemLp uhat ⊤
      (volume.restrict (Sobolev.unitSquare : Set (EuclideanSpace ℝ (Fin 2)))))
    (hv : MemLp vhat ⊤
      (volume.restrict (Sobolev.unitSquare : Set (EuclideanSpace ℝ (Fin 2)))))
    {M_u M_v : ℝ}
    (hMu : (eLpNorm uhat ⊤
      (volume.restrict (Sobolev.unitSquare : Set (EuclideanSpace ℝ (Fin 2))))).toReal ≤ M_u)
    (hMv : (eLpNorm vhat ⊤
      (volume.restrict (Sobolev.unitSquare : Set (EuclideanSpace ℝ (Fin 2))))).toReal ≤ M_v) :
    ‖lotkaVolterraFrechetOp uhat vhat hu hv‖ ≤
      Real.sqrt ((6 + 2 * M_u + 2 * M_v) ^ 2 + (2 * M_u) ^ 2 +
        (4 * M_v) ^ 2 + (4 + 4 * M_u + 2 * M_v) ^ 2) := by
  let C : Fin 2 → Fin 2 → ℝ
    | 0, 0 => 6 + 2 * M_u + 2 * M_v
    | 0, 1 => 2 * M_u
    | 1, 0 => 4 * M_v
    | 1, 1 => 4 + 4 * M_u + 2 * M_v
  have hC : ∀ i j : Fin 2,
      (eLpNorm (lotkaVolterraFrechetMatrix uhat vhat i j) ⊤
        (volume.restrict
          (Sobolev.unitSquare : Set (EuclideanSpace ℝ (Fin 2))))).toReal ≤ C i j := by
    intro i j
    fin_cases i <;> fin_cases j
    · have h := eLpNorm_top_toReal_affine_le hu hv 6 (-2) 2
      have heq : (fun x ↦ (6 : ℝ) + -2 * uhat x + 2 * vhat x) =
          lotkaVolterraFrechetMatrix uhat vhat 0 0 := by ext x; simp; ring
      rw [heq] at h
      dsimp [C]; norm_num at h; linarith
    · have h := eLpNorm_top_toReal_affine_le hu hv 0 2 0
      have heq : (fun x ↦ (0 : ℝ) + 2 * uhat x + 0 * vhat x) =
          lotkaVolterraFrechetMatrix uhat vhat 0 1 := by ext x; simp
      rw [heq] at h
      dsimp [C]; norm_num at h; linarith
    · have h := eLpNorm_top_toReal_affine_le hu hv 0 0 4
      have heq : (fun x ↦ (0 : ℝ) + 0 * uhat x + 4 * vhat x) =
          lotkaVolterraFrechetMatrix uhat vhat 1 0 := by ext x; simp
      rw [heq] at h
      dsimp [C]; norm_num at h; linarith
    · have h := eLpNorm_top_toReal_affine_le hu hv 4 4 (-2)
      have heq : (fun x ↦ (4 : ℝ) + 4 * uhat x + -2 * vhat x) =
          lotkaVolterraFrechetMatrix uhat vhat 1 1 := by ext x; simp; ring
      rw [heq] at h
      dsimp [C]; norm_num at h; linarith
  refine (Sobolev.norm_l2MatrixMulOp_le_of_bound _ _ C hC).trans_eq ?_
  simp only [Fin.sum_univ_two, C]
  ring_nf

/-- Explicit upper bound on `‖Q(\hat{u}, \hat{v}) + Q(\hat{u}, \hat{v})^*‖_{ℬ(X)}` from
`L^\infty` bounds `‖\hat{u}‖_{L^\infty} ≤ M_u` and `‖\hat{v}‖_{L^\infty} ≤ M_v`. -/
theorem symm_lotkaVolterraFrechetOp_bound
    {uhat vhat : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : MemLp uhat ⊤
      (volume.restrict (Sobolev.unitSquare : Set (EuclideanSpace ℝ (Fin 2)))))
    (hv : MemLp vhat ⊤
      (volume.restrict (Sobolev.unitSquare : Set (EuclideanSpace ℝ (Fin 2)))))
    {M_u M_v : ℝ}
    (hMu : (eLpNorm uhat ⊤
      (volume.restrict (Sobolev.unitSquare : Set (EuclideanSpace ℝ (Fin 2))))).toReal ≤ M_u)
    (hMv : (eLpNorm vhat ⊤
      (volume.restrict (Sobolev.unitSquare : Set (EuclideanSpace ℝ (Fin 2))))).toReal ≤ M_v) :
    ‖lotkaVolterraFrechetOp uhat vhat hu hv +
        (lotkaVolterraFrechetOp uhat vhat hu hv).adjoint‖ ≤
      Real.sqrt ((12 + 4 * M_u + 4 * M_v) ^ 2 +
        2 * (2 * M_u + 4 * M_v) ^ 2 + (8 + 8 * M_u + 4 * M_v) ^ 2) := by
  rw [lotkaVolterraFrechetOp_add_adjoint]
  let qsym : Fin 2 → Fin 2 → (EuclideanSpace ℝ (Fin 2) → ℝ) :=
    fun i j x ↦ lotkaVolterraFrechetMatrix uhat vhat i j x +
      lotkaVolterraFrechetMatrix uhat vhat j i x
  let C : Fin 2 → Fin 2 → ℝ
    | 0, 0 => 12 + 4 * M_u + 4 * M_v
    | 0, 1 => 2 * M_u + 4 * M_v
    | 1, 0 => 2 * M_u + 4 * M_v
    | 1, 1 => 8 + 8 * M_u + 4 * M_v
  have hC : ∀ i j : Fin 2,
      (eLpNorm (qsym i j) ⊤
        (volume.restrict
          (Sobolev.unitSquare : Set (EuclideanSpace ℝ (Fin 2))))).toReal ≤ C i j := by
    intro i j
    fin_cases i <;> fin_cases j
    · have h := eLpNorm_top_toReal_affine_le hu hv 12 (-4) 4
      have heq : (fun x ↦ (12 : ℝ) + -4 * uhat x + 4 * vhat x) = qsym 0 0 := by
        ext x; simp [qsym]; ring
      rw [heq] at h
      dsimp [C]; norm_num at h; linarith
    · have h := eLpNorm_top_toReal_affine_le hu hv 0 2 4
      have heq : (fun x ↦ (0 : ℝ) + 2 * uhat x + 4 * vhat x) = qsym 0 1 := by
        ext x; simp [qsym]
      rw [heq] at h
      dsimp [C]; norm_num at h; linarith
    · have h := eLpNorm_top_toReal_affine_le hu hv 0 2 4
      have heq : (fun x ↦ (0 : ℝ) + 2 * uhat x + 4 * vhat x) = qsym 1 0 := by
        ext x; simp [qsym]; ring
      rw [heq] at h
      dsimp [C]; norm_num at h; linarith
    · have h := eLpNorm_top_toReal_affine_le hu hv 8 8 (-4)
      have heq : (fun x ↦ (8 : ℝ) + 8 * uhat x + -4 * vhat x) = qsym 1 1 := by
        ext x; simp [qsym]; ring
      rw [heq] at h
      dsimp [C]; norm_num at h; linarith
  refine (Sobolev.norm_l2MatrixMulOp_le_of_bound _ _ C hC).trans_eq ?_
  simp only [Fin.sum_univ_two, C]
  ring_nf

end LotkaVolterraOperator

/-! ### 4. Certified Inverse Norm Bound `‖L^{-1}‖ ≤ 0.4131` and Non-Degenerate Witness -/

section InverseNormCertification

private lemma inv_sqrt_le_of_lowerBound {lamMin' c : ℝ}
    (hc : 5.86169132 ≤ c) (hclam : c ≤ lamMin') :
    1 / Real.sqrt lamMin' ≤ 0.4131 := by
  have hc_pos : 0 < c := by linarith
  have hsqrt_c_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc_pos
  have hsqrt_le : Real.sqrt c ≤ Real.sqrt lamMin' := Real.sqrt_le_sqrt hclam
  have hsq : (1 : ℝ) < (0.4131 * Real.sqrt c) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hc_pos.le]
    linarith
  have hprod_gt : (1 : ℝ) < 0.4131 * Real.sqrt c := by
    nlinarith
  have hstep1 : 1 / Real.sqrt lamMin' ≤ 1 / Real.sqrt c :=
    one_div_le_one_div_of_le hsqrt_c_pos hsqrt_le
  have hstep2 : 1 / Real.sqrt c ≤ 0.4131 := by
    rw [div_le_iff₀ hsqrt_c_pos]
    linarith
  exact hstep1.trans hstep2

/-- **Table 2 certification (`N = 80, 100`)**: if the minimal eigenvalue `lamMin'` of
equation (4) admits a verified lower bound `5.86169132 ≤ c ≤ lamMin'`, then
`L = A - Q(\hat{u}, \hat{v})` is bijective on `\mathcal{D}(A)` and
`‖L^{-1}‖_{ℬ(X, V)} ≤ 0.4131`. -/
theorem lotkaVolterra_inverse_norm_le_of_lowerBound
    {uhat vhat : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : MemLp uhat ⊤
      (volume.restrict (Sobolev.unitSquare : Set (EuclideanSpace ℝ (Fin 2)))))
    (hv : MemLp vhat ⊤
      (volume.restrict (Sobolev.unitSquare : Set (EuclideanSpace ℝ (Fin 2)))))
    {lamMin' c : ℝ}
    (hmin : IsMinimalEigvalT
      (Sobolev.dirichletProdValueL Sobolev.unitSquare_isBounded 2)
      (Sobolev.isCompactOperator_dirichletProdValueL Sobolev.unitSquare_isBounded 2)
      (Sobolev.denseRange_dirichletProdValueL Sobolev.unitSquare_isBounded 2)
      (Sobolev.not_finiteDimensional_l2ProdSpace Sobolev.unitSquare_nonempty 2)
      (Sobolev.dirichletProdValueL_injective Sobolev.unitSquare_isBounded 2)
      (lotkaVolterraFrechetOp uhat vhat hu hv) lamMin')
    (hc : 5.86169132 ≤ c) (hclam : c ≤ lamMin') :
    ∃ hbij : Function.Bijective
        (perturbedOp
          (Sobolev.dirichletProdValueL Sobolev.unitSquare_isBounded 2)
          (lotkaVolterraFrechetOp uhat vhat hu hv)),
      ‖perturbedInvOp
        (Sobolev.dirichletProdValueL Sobolev.unitSquare_isBounded 2)
        (Sobolev.isCompactOperator_dirichletProdValueL Sobolev.unitSquare_isBounded 2)
        (Sobolev.denseRange_dirichletProdValueL Sobolev.unitSquare_isBounded 2)
        (Sobolev.not_finiteDimensional_l2ProdSpace Sobolev.unitSquare_nonempty 2)
        (Sobolev.dirichletProdValueL_injective Sobolev.unitSquare_isBounded 2)
        (lotkaVolterraFrechetOp uhat vhat hu hv) hbij‖ ≤ 0.4131 := by
  have hpos : 0 < lamMin' := lt_of_lt_of_le (by linarith) hclam
  have hbij := bijective_perturbedOp_of_minimalEigvalT_pos
    (Sobolev.dirichletProdValueL Sobolev.unitSquare_isBounded 2)
    (Sobolev.isCompactOperator_dirichletProdValueL Sobolev.unitSquare_isBounded 2)
    (Sobolev.denseRange_dirichletProdValueL Sobolev.unitSquare_isBounded 2)
    (Sobolev.not_finiteDimensional_l2ProdSpace Sobolev.unitSquare_nonempty 2)
    (Sobolev.dirichletProdValueL_injective Sobolev.unitSquare_isBounded 2)
    (lotkaVolterraFrechetOp uhat vhat hu hv) hmin hpos
  refine ⟨hbij, ?_⟩
  rw [eig_inverse_norm1
    (Sobolev.dirichletProdValueL Sobolev.unitSquare_isBounded 2)
    (Sobolev.isCompactOperator_dirichletProdValueL Sobolev.unitSquare_isBounded 2)
    (Sobolev.denseRange_dirichletProdValueL Sobolev.unitSquare_isBounded 2)
    (Sobolev.not_finiteDimensional_l2ProdSpace Sobolev.unitSquare_nonempty 2)
    (Sobolev.dirichletProdValueL_injective Sobolev.unitSquare_isBounded 2)
    (lotkaVolterraFrechetOp uhat vhat hu hv) hmin hpos hbij]
  exact inv_sqrt_le_of_lowerBound hc hclam

private lemma opT_norm_sq_ge_of_symm_bound
    {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (J : V →L[ℝ] X) (hJ : IsCompactOperator J) (hdense : DenseRange J)
    (hinf : ¬ FiniteDimensional ℝ X) (hJinj : Function.Injective J)
    (Q : X →L[ℝ] X) {c_poinc M : ℝ}
    (hpoinc : ∀ u : V, c_poinc * ‖J u‖ ^ 2 ≤ ‖u‖ ^ 2)
    (hM : ‖Q + Q.adjoint‖ ≤ M) (u : V) :
    (c_poinc - M) * ‖J u‖ ^ 2 ≤ ‖opT J hJ hdense hinf hJinj Q u‖ ^ 2 := by
  have hinner := inner_opT_apply J hJ hdense hinf hJinj Q u u
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hinner
  have hu_sq := hpoinc u
  have hq_quad : ⟪(Q + Q.adjoint) (J u), J u⟫_ℝ ≤ M * ‖J u‖ ^ 2 := by
    calc ⟪(Q + Q.adjoint) (J u), J u⟫_ℝ
        ≤ ‖(Q + Q.adjoint) (J u)‖ * ‖J u‖ := real_inner_le_norm _ _
      _ ≤ (‖Q + Q.adjoint‖ * ‖J u‖) * ‖J u‖ :=
          mul_le_mul_of_nonneg_right ((Q + Q.adjoint).le_opNorm (J u)) (norm_nonneg _)
      _ ≤ (M * ‖J u‖) * ‖J u‖ := by gcongr
      _ = M * ‖J u‖ ^ 2 := by ring
  have hsol_nonneg : 0 ≤ ⟪laplaceSolOp J (Q.adjoint (J u)), Q.adjoint (J u)⟫_ℝ := by
    rw [real_inner_comm]
    exact inner_laplaceSolOp_self_nonneg J (Q.adjoint (J u))
  linarith

/-- **Concrete non-degenerate instantiation on `\Omega = (0, 1)^2`**:
for nontrivial `\hat{u}_0(x) = 1/4`, `\hat{v}_0(x) = 1/4` on `Sobolev.unitSquare`,
verifies:
1. `‖Q + Q^*‖_{ℬ(X)} ≤ 18 < 2 \pi^2`, so `c := 2 \pi^2 - 18 > 0` holds unconditionally for `T`;
2. `exists_minimalEigPairT_of_pos_bound` yields `\lambda_{\min}' > 0` with `IsMinimalEigvalT`;
3. `bijective_perturbedOp_of_minimalEigvalT_pos` certifies invertibility of `L = A - Q`;
4. `eig_inverse_norm1` gives `‖L^{-1}‖_{ℬ(X, V)} = 1 / \sqrt{\lambda_{\min}'}`, and
   `5.86169132 ≤ \lambda_{\min}'` implies `‖L^{-1}‖_{ℬ(X, V)} ≤ 0.4131`. -/
theorem lotkaVolterra_concrete_nondeg_witness
    {uhat₀ vhat₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu_eq : ∀ x, uhat₀ x = 1 / 4) (hv_eq : ∀ x, vhat₀ x = 1 / 4)
    (hu₀ : MemLp uhat₀ ⊤
      (volume.restrict (Sobolev.unitSquare : Set (EuclideanSpace ℝ (Fin 2)))))
    (hv₀ : MemLp vhat₀ ⊤
      (volume.restrict (Sobolev.unitSquare : Set (EuclideanSpace ℝ (Fin 2))))) :
    uhat₀ ≠ 0 ∧ vhat₀ ≠ 0 ∧
      ‖lotkaVolterraFrechetOp uhat₀ vhat₀ hu₀ hv₀ +
        (lotkaVolterraFrechetOp uhat₀ vhat₀ hu₀ hv₀).adjoint‖ < 2 * Real.pi ^ 2 ∧
      ∃ lamMin' : ℝ,
        IsMinimalEigvalT
          (Sobolev.dirichletProdValueL Sobolev.unitSquare_isBounded 2)
          (Sobolev.isCompactOperator_dirichletProdValueL Sobolev.unitSquare_isBounded 2)
          (Sobolev.denseRange_dirichletProdValueL Sobolev.unitSquare_isBounded 2)
          (Sobolev.not_finiteDimensional_l2ProdSpace Sobolev.unitSquare_nonempty 2)
          (Sobolev.dirichletProdValueL_injective Sobolev.unitSquare_isBounded 2)
          (lotkaVolterraFrechetOp uhat₀ vhat₀ hu₀ hv₀) lamMin' ∧
        ∃ hbij : Function.Bijective
          (perturbedOp
            (Sobolev.dirichletProdValueL Sobolev.unitSquare_isBounded 2)
            (lotkaVolterraFrechetOp uhat₀ vhat₀ hu₀ hv₀)),
          0 < lamMin' ∧
            ‖perturbedInvOp
              (Sobolev.dirichletProdValueL Sobolev.unitSquare_isBounded 2)
              (Sobolev.isCompactOperator_dirichletProdValueL
                Sobolev.unitSquare_isBounded 2)
              (Sobolev.denseRange_dirichletProdValueL Sobolev.unitSquare_isBounded 2)
              (Sobolev.not_finiteDimensional_l2ProdSpace Sobolev.unitSquare_nonempty 2)
              (Sobolev.dirichletProdValueL_injective Sobolev.unitSquare_isBounded 2)
              (lotkaVolterraFrechetOp uhat₀ vhat₀ hu₀ hv₀) hbij‖ = 1 / Real.sqrt lamMin' ∧
            (5.86169132 ≤ lamMin' →
              ‖perturbedInvOp
                (Sobolev.dirichletProdValueL Sobolev.unitSquare_isBounded 2)
                (Sobolev.isCompactOperator_dirichletProdValueL
                  Sobolev.unitSquare_isBounded 2)
                (Sobolev.denseRange_dirichletProdValueL Sobolev.unitSquare_isBounded 2)
                (Sobolev.not_finiteDimensional_l2ProdSpace Sobolev.unitSquare_nonempty 2)
                (Sobolev.dirichletProdValueL_injective Sobolev.unitSquare_isBounded 2)
                (lotkaVolterraFrechetOp uhat₀ vhat₀ hu₀ hv₀) hbij‖ ≤ 0.4131) := by
  let μ := volume.restrict (Sobolev.unitSquare : Set (EuclideanSpace ℝ (Fin 2)))
  have : NeZero μ := neZero_volume_unitSquare
  have hu_fun : uhat₀ = fun _ ↦ 1 / 4 := funext hu_eq
  have hv_fun : vhat₀ = fun _ ↦ 1 / 4 := funext hv_eq
  have hu_ne : uhat₀ ≠ 0 := fun h ↦ by
    have := congrFun h 0
    rw [hu_fun] at this
    norm_num at this
  have hv_ne : vhat₀ ≠ 0 := fun h ↦ by
    have := congrFun h 0
    rw [hv_fun] at this
    norm_num at this
  have hu_norm : (eLpNorm uhat₀ ⊤ μ).toReal ≤ 1 / 4 := by
    rw [hu_fun, eLpNorm_const (1 / 4 : ℝ) (by norm_num) (NeZero.ne μ)]
    simp only [ENNReal.toReal_top, div_zero, ENNReal.rpow_zero, mul_one,
      Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)]
    norm_num
  have hv_norm : (eLpNorm vhat₀ ⊤ μ).toReal ≤ 1 / 4 := by
    rw [hv_fun, eLpNorm_const (1 / 4 : ℝ) (by norm_num) (NeZero.ne μ)]
    simp only [ENNReal.toReal_top, div_zero, ENNReal.rpow_zero, mul_one,
      Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)]
    norm_num
  have hQsym_le :
      ‖lotkaVolterraFrechetOp uhat₀ vhat₀ hu₀ hv₀ +
          (lotkaVolterraFrechetOp uhat₀ vhat₀ hu₀ hv₀).adjoint‖ ≤ 18 := by
    have hb := symm_lotkaVolterraFrechetOp_bound hu₀ hv₀ hu_norm hv_norm
    have hnum :
        Real.sqrt ((12 + 4 * (1 / 4 : ℝ) + 4 * (1 / 4 : ℝ)) ^ 2 +
          2 * (2 * (1 / 4 : ℝ) + 4 * (1 / 4 : ℝ)) ^ 2 +
          (8 + 8 * (1 / 4 : ℝ) + 4 * (1 / 4 : ℝ)) ^ 2) ≤ 18 := by
      rw [show (18 : ℝ) = Real.sqrt (18 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_le_sqrt (by norm_num)
    exact hb.trans hnum
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_sq : (9.869 : ℝ) < Real.pi ^ 2 := by nlinarith
  have hQsym_lt :
      ‖lotkaVolterraFrechetOp uhat₀ vhat₀ hu₀ hv₀ +
          (lotkaVolterraFrechetOp uhat₀ vhat₀ hu₀ hv₀).adjoint‖ < 2 * Real.pi ^ 2 := by
    linarith
  have hc_pos : 0 < 2 * Real.pi ^ 2 - 18 := by linarith
  have hpoinc :
      ∀ u : Sobolev.DirichletProdSpace Sobolev.unitSquare_isBounded 2,
        2 * Real.pi ^ 2 *
            ‖Sobolev.dirichletProdValueL Sobolev.unitSquare_isBounded 2 u‖ ^ 2 ≤
          ‖u‖ ^ 2 := by
    intro u
    have hp := Sobolev.norm_dirichletProdValueL_unitSquare_le 2 u
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hp 2
    rw [mul_pow, show (1 / (Real.sqrt 2 * Real.pi)) ^ 2 = (2 * Real.pi ^ 2)⁻¹ by
      rw [one_div, inv_pow, mul_pow, Real.sq_sqrt zero_le_two]] at hsq
    have hpos2 : 0 < 2 * Real.pi ^ 2 := by positivity
    calc 2 * Real.pi ^ 2 *
            ‖Sobolev.dirichletProdValueL Sobolev.unitSquare_isBounded 2 u‖ ^ 2
        ≤ 2 * Real.pi ^ 2 * ((2 * Real.pi ^ 2)⁻¹ * ‖u‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsq hpos2.le
      _ = ‖u‖ ^ 2 := by field_simp [hpos2.ne']
  have hlb := opT_norm_sq_ge_of_symm_bound
    (Sobolev.dirichletProdValueL Sobolev.unitSquare_isBounded 2)
    (Sobolev.isCompactOperator_dirichletProdValueL Sobolev.unitSquare_isBounded 2)
    (Sobolev.denseRange_dirichletProdValueL Sobolev.unitSquare_isBounded 2)
    (Sobolev.not_finiteDimensional_l2ProdSpace Sobolev.unitSquare_nonempty 2)
    (Sobolev.dirichletProdValueL_injective Sobolev.unitSquare_isBounded 2)
    (lotkaVolterraFrechetOp uhat₀ vhat₀ hu₀ hv₀) hpoinc hQsym_le
  obtain ⟨lamMin', hpos, hmin, _, _⟩ := exists_minimalEigPairT_of_pos_bound
    (Sobolev.dirichletProdValueL Sobolev.unitSquare_isBounded 2)
    (Sobolev.isCompactOperator_dirichletProdValueL Sobolev.unitSquare_isBounded 2)
    (Sobolev.denseRange_dirichletProdValueL Sobolev.unitSquare_isBounded 2)
    (Sobolev.not_finiteDimensional_l2ProdSpace Sobolev.unitSquare_nonempty 2)
    (Sobolev.dirichletProdValueL_injective Sobolev.unitSquare_isBounded 2)
    (lotkaVolterraFrechetOp uhat₀ vhat₀ hu₀ hv₀) hc_pos hlb
  have hbij := bijective_perturbedOp_of_minimalEigvalT_pos
    (Sobolev.dirichletProdValueL Sobolev.unitSquare_isBounded 2)
    (Sobolev.isCompactOperator_dirichletProdValueL Sobolev.unitSquare_isBounded 2)
    (Sobolev.denseRange_dirichletProdValueL Sobolev.unitSquare_isBounded 2)
    (Sobolev.not_finiteDimensional_l2ProdSpace Sobolev.unitSquare_nonempty 2)
    (Sobolev.dirichletProdValueL_injective Sobolev.unitSquare_isBounded 2)
    (lotkaVolterraFrechetOp uhat₀ vhat₀ hu₀ hv₀) hmin hpos
  have hnorm_eq := eig_inverse_norm1
    (Sobolev.dirichletProdValueL Sobolev.unitSquare_isBounded 2)
    (Sobolev.isCompactOperator_dirichletProdValueL Sobolev.unitSquare_isBounded 2)
    (Sobolev.denseRange_dirichletProdValueL Sobolev.unitSquare_isBounded 2)
    (Sobolev.not_finiteDimensional_l2ProdSpace Sobolev.unitSquare_nonempty 2)
    (Sobolev.dirichletProdValueL_injective Sobolev.unitSquare_isBounded 2)
    (lotkaVolterraFrechetOp uhat₀ vhat₀ hu₀ hv₀) hmin hpos hbij
  refine ⟨hu_ne, hv_ne, hQsym_lt,
    lamMin', hmin, hbij, hpos, hnorm_eq, fun hlam ↦ ?_⟩
  rw [hnorm_eq]
  exact inv_sqrt_le_of_lowerBound le_rfl hlam

/-- End-to-end Table 2 certification (lines 727–796): combining the Temple–Lehmann–Goerisch
spectral-gap refinement (`temple_opT_lower_bound`) on `(0, 1)^2` with Theorem 2.1
(`eig_inverse_norm1`) certifies bijectivity of `L = A - Q(\hat{u}, \hat{v})` and
`‖L^{-1}‖ ≤ 0.4131` whenever the Temple bound is at least `5.86169132`. -/
theorem lotkaVolterra_inverse_norm_le_of_temple
    {uhat vhat : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : MemLp uhat ⊤ (volume.restrict (Sobolev.unitSquare : Set (EuclideanSpace ℝ (Fin 2)))))
    (hv : MemLp vhat ⊤ (volume.restrict (Sobolev.unitSquare : Set (EuclideanSpace ℝ (Fin 2)))))
    (V_h : Submodule ℝ (Sobolev.DirichletProdSpace Sobolev.unitSquare_isBounded 2))
    [FiniteDimensional ℝ V_h] {σ : ℝ}
    (hσ : ‖lotkaVolterraFrechetOp uhat vhat hu hv +
      (lotkaVolterraFrechetOp uhat vhat hu hv).adjoint‖ < σ)
    {w : Sobolev.DirichletProdSpace Sobolev.unitSquare_isBounded 2}
    (hw : Sobolev.dirichletProdValueL Sobolev.unitSquare_isBounded 2 w ≠ 0)
    {r : Sobolev.L2ProdSpace Sobolev.unitSquare 2}
    (hr : ∀ v : Sobolev.DirichletProdSpace Sobolev.unitSquare_isBounded 2,
      approxBilinForm (Sobolev.dirichletProdValueL Sobolev.unitSquare_isBounded 2)
        (lotkaVolterraFrechetOp uhat vhat hu hv) V_h w v =
      ⟪r, Sobolev.dirichletProdValueL Sobolev.unitSquare_isBounded 2 v⟫_ℝ)
    {ν : ℝ}
    (hην : approxBilinForm (Sobolev.dirichletProdValueL Sobolev.unitSquare_isBounded 2)
      (lotkaVolterraFrechetOp uhat vhat hu hv) V_h w w /
      ‖Sobolev.dirichletProdValueL Sobolev.unitSquare_isBounded 2 w‖ ^ 2 < ν)
    (hν : ν + σ ≤
      (isCoercive_shiftedBilinForm
        (Sobolev.dirichletProdValueL Sobolev.unitSquare_isBounded 2)
        (lotkaVolterraFrechetOp uhat vhat hu hv) V_h hσ).variationalEigval
        (shiftedBilinForm_symm
          (Sobolev.dirichletProdValueL Sobolev.unitSquare_isBounded 2)
          (lotkaVolterraFrechetOp uhat vhat hu hv) V_h σ)
        (Sobolev.dirichletProdValueL Sobolev.unitSquare_isBounded 2)
        (Sobolev.isCompactOperator_dirichletProdValueL Sobolev.unitSquare_isBounded 2)
        (Sobolev.denseRange_dirichletProdValueL Sobolev.unitSquare_isBounded 2)
        (Sobolev.not_finiteDimensional_l2ProdSpace Sobolev.unitSquare_nonempty 2) 1)
    (htemple_num : (5.86169132 : ℝ) ≤
      approxBilinForm (Sobolev.dirichletProdValueL Sobolev.unitSquare_isBounded 2)
        (lotkaVolterraFrechetOp uhat vhat hu hv) V_h w w /
        ‖Sobolev.dirichletProdValueL Sobolev.unitSquare_isBounded 2 w‖ ^ 2 -
      ‖r - (approxBilinForm (Sobolev.dirichletProdValueL Sobolev.unitSquare_isBounded 2)
        (lotkaVolterraFrechetOp uhat vhat hu hv) V_h w w /
        ‖Sobolev.dirichletProdValueL Sobolev.unitSquare_isBounded 2 w‖ ^ 2) •
        Sobolev.dirichletProdValueL Sobolev.unitSquare_isBounded 2 w‖ ^ 2 /
        (‖Sobolev.dirichletProdValueL Sobolev.unitSquare_isBounded 2 w‖ ^ 2 *
          (ν - approxBilinForm
            (Sobolev.dirichletProdValueL Sobolev.unitSquare_isBounded 2)
            (lotkaVolterraFrechetOp uhat vhat hu hv) V_h w w /
            ‖Sobolev.dirichletProdValueL Sobolev.unitSquare_isBounded 2 w‖ ^ 2))) :
    ∃ hbij : Function.Bijective
        (perturbedOp (Sobolev.dirichletProdValueL Sobolev.unitSquare_isBounded 2)
          (lotkaVolterraFrechetOp uhat vhat hu hv)),
      ‖perturbedInvOp (Sobolev.dirichletProdValueL Sobolev.unitSquare_isBounded 2)
        (Sobolev.isCompactOperator_dirichletProdValueL Sobolev.unitSquare_isBounded 2)
        (Sobolev.denseRange_dirichletProdValueL Sobolev.unitSquare_isBounded 2)
        (Sobolev.not_finiteDimensional_l2ProdSpace Sobolev.unitSquare_nonempty 2)
        (Sobolev.dirichletProdValueL_injective Sobolev.unitSquare_isBounded 2)
        (lotkaVolterraFrechetOp uhat vhat hu hv) hbij‖ ≤ 0.4131 := by
  let J := Sobolev.dirichletProdValueL Sobolev.unitSquare_isBounded 2
  let hJ := Sobolev.isCompactOperator_dirichletProdValueL Sobolev.unitSquare_isBounded 2
  let hdense := Sobolev.denseRange_dirichletProdValueL Sobolev.unitSquare_isBounded 2
  let hinf := Sobolev.not_finiteDimensional_l2ProdSpace Sobolev.unitSquare_nonempty 2
  let hJinj := Sobolev.dirichletProdValueL_injective Sobolev.unitSquare_isBounded 2
  let Q := lotkaVolterraFrechetOp uhat vhat hu hv
  have hlb_opT := temple_opT_lower_bound J hJ hJinj hdense hinf Q V_h hσ hw hr hην hν
  have h586 : ∀ u, (5.86169132 : ℝ) * ‖J u‖ ^ 2 ≤ ‖opT J hJ hdense hinf hJinj Q u‖ ^ 2 :=
    fun u ↦ (mul_le_mul_of_nonneg_right htemple_num (sq_nonneg ‖J u‖)).trans (hlb_opT u)
  obtain ⟨lamMin', hpos, hmin, u₀, hu₀⟩ :=
    exists_minimalEigPairT_of_pos_bound J hJ hdense hinf hJinj Q (by norm_num) h586
  rw [isEigPairT_iff] at hu₀
  have hbij := bijective_perturbedOp_of_minimalEigvalT_pos J hJ hdense hinf hJinj Q hmin hpos
  have hJu₀ : 0 < ‖J u₀‖ ^ 2 :=
    sq_pos_of_ne_zero (norm_ne_zero_iff.mpr fun h ↦ hu₀.1 (hJinj (h.trans (map_zero J).symm)))
  have hclam : (5.86169132 : ℝ) ≤ lamMin' := by
    have h1 := h586 u₀
    have h2 := hu₀.2 u₀
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h2
    rw [h2] at h1
    exact le_of_mul_le_mul_right h1 hJu₀
  refine ⟨hbij, ?_⟩
  rw [eig_inverse_norm1 J hJ hdense hinf hJinj Q hmin hpos hbij]
  exact inv_sqrt_le_of_lowerBound le_rfl hclam

/-! ### 5. Formalization Notes Counterexamples (`arXiv:1910.02200`) -/

/-- Counterexample for Remark 2.2 (`main.tex` line 397): on `V = (H^1_0((0, 1)^2))^2` and
`X = (L^2((0, 1)^2))^2` with `Q = 0`, for the first eigenmode witness `w = unitSquareWitnessVec`
and `u = A^{-1/2} w ∈ V`, we have `T^* u = A^{1/2} u = J w` (`w ∈ V`), and
`⟪T^* u, T^* u⟫_X = ‖u‖_V^2`, whereas `‖w‖_V^2 ≠ ‖u‖_V^2`. Thus the Remark 2.2 expansion equals
`(T^* u, T^* v)_X` rather than `(T^* u, T^* v)_V`. -/
theorem erratum_remark22_inner_Tstar_V_ne_X :
    let J := Sobolev.dirichletProdValueL Sobolev.unitSquare_isBounded 2
    let hJ := Sobolev.isCompactOperator_dirichletProdValueL Sobolev.unitSquare_isBounded 2
    let hdense := Sobolev.denseRange_dirichletProdValueL Sobolev.unitSquare_isBounded 2
    let hinf := Sobolev.not_finiteDimensional_l2ProdSpace Sobolev.unitSquare_nonempty 2
    let hJinj := Sobolev.dirichletProdValueL_injective Sobolev.unitSquare_isBounded 2
    let w := Sobolev.unitSquareWitnessVec
    let u := (sqrtEquiv J hJ hdense hinf hJinj).symm (J w)
    opTStar J hJ hdense hinf hJinj 0 u = J w ∧
      ⟪opTStar J hJ hdense hinf hJinj 0 u, opTStar J hJ hdense hinf hJinj 0 u⟫_ℝ = ‖u‖ ^ 2 ∧
      ‖w‖ ^ 2 ≠ ‖u‖ ^ 2 := by
  intro J hJ hdense hinf hJinj w u
  have hTstar : opTStar J hJ hdense hinf hJinj 0 u = J w := by
    rw [opTStar_apply J hJ hdense hinf hJinj, zero_apply, sub_zero]
    exact (sqrtEquiv J hJ hdense hinf hJinj).apply_symm_apply (J w)
  have hinnerX :
      ⟪opTStar J hJ hdense hinf hJinj 0 u, opTStar J hJ hdense hinf hJinj 0 u⟫_ℝ = ‖u‖ ^ 2 := by
    rw [inner_opTStar_apply J hJ hdense hinf hJinj]
    simp
  have hu_norm : ‖u‖ ^ 2 = ‖J w‖ ^ 2 := by
    rw [show u = (sqrtEquiv J hJ hdense hinf hJinj).symm (J w) from rfl,
      LinearIsometryEquiv.norm_map]
  have hw_norm : ‖J w‖ = (1 / (Real.sqrt 2 * Real.pi)) * ‖w‖ :=
    Sobolev.norm_dirichletProdValueL_unitSquareWitnessVec_eq
  have hw_ne : w ≠ 0 := Sobolev.unitSquareWitnessVec_ne_zero
  have hw_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hw_ne)
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_sq : (9.869 : ℝ) < Real.pi ^ 2 := by nlinarith
  have hne : ‖w‖ ^ 2 ≠ ‖u‖ ^ 2 := by
    rw [hu_norm, hw_norm, mul_pow,
      show (1 / (Real.sqrt 2 * Real.pi)) ^ 2 = (2 * Real.pi ^ 2)⁻¹ by
        rw [one_div, inv_pow, mul_pow, Real.sq_sqrt zero_le_two]]
    intro heq
    have h1 : (2 * Real.pi ^ 2)⁻¹ * ‖w‖ ^ 2 = 1 * ‖w‖ ^ 2 := by linarith
    have h2 : (2 * Real.pi ^ 2)⁻¹ = 1 := mul_right_cancel₀ hw_pos.ne' h1
    have hpos2 : 0 < 2 * Real.pi ^ 2 := by positivity
    have h3 : 2 * Real.pi ^ 2 = 1 := by
      have := congrArg (fun t : ℝ ↦ t * (2 * Real.pi ^ 2)) h2
      rw [inv_mul_cancel₀ hpos2.ne', one_mul] at this
      exact this.symm
    linarith
  exact ⟨hTstar, hinnerX, hne⟩

/-- Counterexample for Section 4 (`main.tex` line 722): the inline formula omitting `4 +` in
`(4\hat{u} - 2\hat{v})v` differs from the true Fréchet derivative `(4 + 4\hat{u} - 2\hat{v})v` in
equation (23) (line 718) on `(L^2((0, 1)^2))^2`. -/
theorem erratum_lotkaVolterra_inline_Q_ne_frechet :
    let uhat : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1 / 4
    let vhat : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1 / 4
    let qWrong : Fin 2 → Fin 2 → (EuclideanSpace ℝ (Fin 2) → ℝ) := fun i j x ↦
      match i, j with
      | 0, 0 => 6 - 2 * uhat x + 2 * vhat x
      | 0, 1 => 2 * uhat x
      | 1, 0 => 4 * vhat x
      | 1, 1 => 4 * uhat x - 2 * vhat x
    have hqWrong : ∀ i j,
        MemLp (qWrong i j) ⊤
          (volume.restrict (Sobolev.unitSquare : Set (EuclideanSpace ℝ (Fin 2)))) := by
      intro i j
      fin_cases i <;> fin_cases j <;> dsimp [qWrong, uhat, vhat] <;> exact memLp_top_const _
    have hu : MemLp uhat ⊤
        (volume.restrict (Sobolev.unitSquare : Set (EuclideanSpace ℝ (Fin 2)))) :=
      memLp_top_const _
    have hv : MemLp vhat ⊤
        (volume.restrict (Sobolev.unitSquare : Set (EuclideanSpace ℝ (Fin 2)))) :=
      memLp_top_const _
    lotkaVolterraFrechetOp uhat vhat hu hv ≠ Sobolev.l2MatrixMulOp qWrong hqWrong := by
  intro uhat vhat qWrong hqWrong hu hv heq
  let μ := volume.restrict (Sobolev.unitSquare : Set (EuclideanSpace ℝ (Fin 2)))
  have : NeZero μ := neZero_volume_unitSquare
  have : Fact (volume (Sobolev.unitSquare : Set (EuclideanSpace ℝ (Fin 2))) < ⊤) :=
    ⟨Sobolev.unitSquare_isBounded.measure_lt_top⟩
  have h1mem : MemLp (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) 2 μ := memLp_const (1 : ℝ)
  let z : Sobolev.L2ProdSpace Sobolev.unitSquare 2 :=
    WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 1 then h1mem.toLp (fun _ ↦ 1) else 0)
  have hz1 : z 1 = h1mem.toLp (fun _ ↦ 1) := rfl
  have hz0 : z 0 = 0 := rfl
  have happ := congrFun (congrArg (fun T ↦ (T z).ofLp) heq) 1
  have h1 : ∀ᵐ x : EuclideanSpace ℝ (Fin 2) ∂μ,
      (lotkaVolterraFrechetOp uhat vhat hu hv z 1 : EuclideanSpace ℝ (Fin 2) → ℝ) x =
        ∑ j : Fin 2, lotkaVolterraFrechetMatrix uhat vhat 1 j x * z j x :=
    Sobolev.l2MatrixMulOp_apply_ae
      (lotkaVolterraFrechetMatrix uhat vhat) (memLp_lotkaVolterraFrechetMatrix hu hv) z 1
  have h2 : ∀ᵐ x : EuclideanSpace ℝ (Fin 2) ∂μ,
      (Sobolev.l2MatrixMulOp qWrong hqWrong z 1 : EuclideanSpace ℝ (Fin 2) → ℝ) x =
        ∑ j : Fin 2, qWrong 1 j x * z j x :=
    Sobolev.l2MatrixMulOp_apply_ae qWrong hqWrong z 1
  have hae : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ((lotkaVolterraFrechetOp uhat vhat hu hv z).ofLp 1 : EuclideanSpace ℝ (Fin 2) → ℝ) x) =ᵐ[μ]
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ((Sobolev.l2MatrixMulOp qWrong hqWrong z).ofLp 1 : EuclideanSpace ℝ (Fin 2) → ℝ) x) :=
    Filter.EventuallyEq.of_eq (congrArg (⇑) happ)
  have hae_val : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ∑ j : Fin 2, lotkaVolterraFrechetMatrix uhat vhat 1 j x * z j x) =ᵐ[μ]
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ ∑ j : Fin 2, qWrong 1 j x * z j x) := by
    filter_upwards [h1, hae, h2] with x hx1 hxe hx2
    exact hx1.symm.trans (hxe.trans hx2)
  have hae_z1 : (z 1 : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
    rw [hz1]
    exact MemLp.coeFn_toLp h1mem
  have hae_z0 : (z 0 : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
    rw [hz0]
    exact MeasureTheory.Lp.coeFn_zero _ 2 μ
  have hae_diff : (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (4 : ℝ)) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hae_val, hae_z1, hae_z0] with x hxv hz1x hz0x
    simp only [Fin.sum_univ_two, lotkaVolterraFrechetMatrix_one_zero,
      lotkaVolterraFrechetMatrix_one_one, qWrong, uhat, vhat, hz0x, hz1x, mul_zero,
      zero_add, mul_one] at hxv
    linarith
  obtain ⟨x, hx⟩ := hae_diff.exists
  norm_num at hx

end InverseNormCertification

end Papers.arxiv_1910_02200

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong Ren, Cunhua Pan, Yansha Deng, Maged
   Elkashlan, Arumugam Nallanathan, "Joint Pilot and Payload Power Allocation for
   Massive-MIMO-enabled URLLC IIoT Networks", arXiv:1912.12438 (v1),
   https://arxiv.org/abs/1912.12438. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1912_12438.Defs
public import Papers.arxiv_1912_12438.RateCalculus
public import PaperLib.Optimization.GeometricProgramming.Basic
public import PaperLib.Optimization.GeometricProgramming.Condensation
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FinCases

/-!
# Zero-Forcing SINR Condensation, Theorem 3, and GP Constraint `(46)`

Formalization of the ZF SINR product reformulation `(41)`, Lemma 5, GP condensation link,
Theorem 3 `(42)`–`(44)`, and the posynomial GP form of condensed ZF SINR constraint `(46)`
(`Massive_MIMO_URLLC.tex:555-605, 646-669, 998-1039`, Section 4 & Appendix E) for
`arXiv:1912.12438v1`, using standard Lean axioms.

## Main declarations

- `Papers.arxiv_1912_12438.zfEffSinr_eq_prod`, `Papers.arxiv_1912_12438.zfCondExp`,
  `Papers.arxiv_1912_12438.zfCondCoeff`, `Papers.arxiv_1912_12438.zfProdFun`,
  `Papers.arxiv_1912_12438.zfProdMonomial`
- `Papers.arxiv_1912_12438.one_add_div_rpow_ge_self`,
  `Papers.arxiv_1912_12438.one_add_div_rpow_eq_iff`,
  `Papers.arxiv_1912_12438.one_add_mul_div_rpow_le`,
  `Papers.arxiv_1912_12438.zfProdMonomial_le_zfProdFun`,
  `Papers.arxiv_1912_12438.zfProdMonomial_eq_zfProdFun_iff`,
  `Papers.arxiv_1912_12438.hasFDerivAt_zfProdMonomial_eq`
- `Papers.arxiv_1912_12438.zfCondSinrBound`,
  `Papers.arxiv_1912_12438.zfEffSinr_ge_of_zfCondSinrBound`,
  `Papers.arxiv_1912_12438.zfCondSinrBound_self_iff`,
  `Papers.arxiv_1912_12438.zfCondSinrBound_self_of_zfCondSinrBound`
- `Papers.arxiv_1912_12438.ZfVarIdx`, `Papers.arxiv_1912_12438.zfPack`,
  `Papers.arxiv_1912_12438.ZfSinrIneqTermIdx`, `Papers.arxiv_1912_12438.zfSinrIneqPosy`,
  `Papers.arxiv_1912_12438.zfSinrIneqPosy_eval_le_one_iff`

## Source correspondence

Compiled `Massive_MIMO_URLLC.tex` (`arXiv:1912.12438v1`):
- Section 4.1 (`:555-605`): eqs. `(41)`–`(46)` and Theorem 3.
- Section 4.2 (`:646-669`): eqs. `(48)`–`(51)` for condensed ZF SINR feasibility invariance.
- Appendix E (`:998-1039`): proof of Theorem 3 (eqs. `(71)`–`(75)`) and Lemma 5.

## Formalization notes

Theorem 3 (`Massive_MIMO_URLLC.tex:561-585`) states $\breve{x}_i \ge 0$, while
`zfProdMonomial_le_zfProdFun`, `zfProdMonomial_self`, and `hasFDerivAt_zfProdMonomial_eq`
require $0 < \breve{x}_i$ so that $\breve{x}_i^{\tau_i} \ne 0$ in eq. `(43)` and
$\partial Y/\partial x_i(\breve{\mathbf{x}}) = \partial W/\partial x_i(\breve{\mathbf{x}})$
holds in eq. `(44)`. Every zero-forcing QoS-feasible iterate satisfies $\breve{x}_i > 0$.
-/

public section

noncomputable section

namespace Papers.arxiv_1912_12438

open Finset Real

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma prod_rpow_ite_eq {K : ℕ} (f : Fin K → ℝ) (k : Fin K) (c : ℝ) :
    ∏ j : Fin K, (f j) ^ (if j = k then c else 0) = (f k) ^ c := by
  rw [Finset.prod_eq_single k (fun j _ hj ↦ by simp [hj])
    (fun h ↦ absurd (Finset.mem_univ k) h)]
  simp

private lemma monomial_eval_div {ι : Type*} [Fintype ι] (m₁ m₂ : Optimization.Monomial ι)
    {x : ι → ℝ} (hx : ∀ i, 0 < x i) :
    Optimization.Monomial.eval
      { coeff := m₁.coeff / m₂.coeff
        coeff_pos := div_pos m₁.coeff_pos m₂.coeff_pos
        exp := m₁.exp - m₂.exp } x = m₁.eval x / m₂.eval x := by
  rw [Optimization.Monomial.eval_def, Optimization.Monomial.eval_def,
    Optimization.Monomial.eval_def, mul_div_mul_comm, ← Finset.prod_div_distrib]
  congr 1; exact Finset.prod_congr rfl fun i _ ↦ Real.rpow_sub (hx i) (m₁.exp i) (m₂.exp i)

/-! ### 1. ZF SINR Product Reformulation (`eq. (41)`) -/

/-- Exact product reformulation of the zero-forcing effective SINR (`eq. (41)`). -/
theorem zfEffSinr_eq_prod {K M : ℕ} {α pP pD : Fin K → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hpP : ∀ i, 0 ≤ pP i) (k : Fin K) :
    zfEffSinr K M α pP pD k =
      (((M : ℝ) - (K : ℝ)) * α k ^ 2 * (K : ℝ) * pP k * pD k *
          ∏ i : Fin K, (1 + α i * (K : ℝ) * pP i)) /
        ((1 + α k * (K : ℝ) * pP k) *
          (∑ i : Fin K, pD i * α i * ∏ j ∈ Finset.univ.erase i, (1 + α j * (K : ℝ) * pP j) +
            ∏ i : Fin K, (1 + α i * (K : ℝ) * pP i))) := by
  let D : Fin K → ℝ := fun i ↦ 1 + α i * (K : ℝ) * pP i
  have hDpos : ∀ i, 0 < D i := fun i ↦ by dsimp [D]; have := hα i; have := hpP i; positivity
  let P : ℝ := ∏ i : Fin K, D i
  have hPpos : 0 < P := Finset.prod_pos fun i _ ↦ hDpos i
  have hDPne : D k * P ≠ 0 := (mul_pos (hDpos k) hPpos).ne'
  have hDk_eq : α k * (K : ℝ) * pP k + 1 = D k := by dsimp [D]; ring
  have hsplit : ∀ i : Fin K, D i * ∏ j ∈ Finset.univ.erase i, D j = P := fun i ↦
    Finset.mul_prod_erase Finset.univ D (Finset.mem_univ i)
  have hnum :
      ((M : ℝ) - (K : ℝ)) * pilotEstVar (α k) K (pP k) * pD k * (D k * P) =
        ((M : ℝ) - (K : ℝ)) * α k ^ 2 * (K : ℝ) * pP k * pD k * P := by
    rw [pilotEstVar_def, hDk_eq]; field_simp [(hDpos k).ne']
  have hsumP :
      ((∑ i : Fin K, pD i * pilotErrVar (α i) K (pP i)) + 1) * P =
        ∑ i : Fin K, pD i * α i * ∏ j ∈ Finset.univ.erase i, D j + P := by
    rw [add_mul, one_mul, Finset.sum_mul]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pilotErrVar_def, show α i * (K : ℝ) * pP i + 1 = D i by dsimp [D]; ring, ← hsplit i]
    field_simp [(hDpos i).ne']
  have hsum :
      ((∑ i : Fin K, pD i * pilotErrVar (α i) K (pP i)) + 1) * (D k * P) =
        D k * (∑ i : Fin K, pD i * α i * ∏ j ∈ Finset.univ.erase i, D j + P) := by
    rw [← mul_assoc, mul_comm _ (D k), mul_assoc, hsumP]
  rw [zfEffSinr_def, ← mul_div_mul_right _ _ hDPne, hnum, hsum]

/-! ### 2. Lemma 5, GP Condensation Link, and Theorem 3 (`eqs. (42)–(44)`, Appendix E) -/

/-- Monomial condensation exponent $\tau_i = \breve{x}_i / (1 + \breve{x}_i)$ (`eq. (43)`). -/
def zfCondExp {K : ℕ} (xTilde : Fin K → ℝ) (i : Fin K) : ℝ :=
  xTilde i / (1 + xTilde i)

/-- Definitional unfolding of `zfCondExp`. -/
theorem zfCondExp_def {K : ℕ} (xTilde : Fin K → ℝ) :
    zfCondExp xTilde = fun i ↦ xTilde i / (1 + xTilde i) := by rfl

/-- Pointwise evaluation of `zfCondExp`. -/
@[simp] theorem zfCondExp_apply {K : ℕ} (xTilde : Fin K → ℝ) (i : Fin K) :
    zfCondExp xTilde i = xTilde i / (1 + xTilde i) := by rfl

/-- Connection `zfCondExp xTilde i = logOneAddApproxCoeff (xTilde i)`. -/
theorem zfCondExp_eq_logOneAddApproxCoeff {K : ℕ} (xTilde : Fin K → ℝ) (i : Fin K) :
    zfCondExp xTilde i = logOneAddApproxCoeff (xTilde i) := by
  rw [zfCondExp_apply, logOneAddApproxCoeff_def]

/-- Strict positivity `0 < zfCondExp xTilde i` whenever `0 < xTilde i`. -/
theorem zfCondExp_pos {K : ℕ} {xTilde : Fin K → ℝ} (hxt : ∀ i, 0 < xTilde i) (i : Fin K) :
    0 < zfCondExp xTilde i := by
  rw [zfCondExp_apply]; have := hxt i; positivity

/-- Monomial condensation prefactor
$\lambda = \prod_i (1 + \breve{x}_i) / \prod_i \breve{x}_i^{\tau_i}$ (`eq. (43)`). -/
def zfCondCoeff {K : ℕ} (xTilde : Fin K → ℝ) : ℝ :=
  (∏ i : Fin K, (1 + xTilde i)) / (∏ i : Fin K, (xTilde i) ^ zfCondExp xTilde i)

/-- Definitional unfolding of `zfCondCoeff`. -/
theorem zfCondCoeff_def {K : ℕ} (xTilde : Fin K → ℝ) :
    zfCondCoeff xTilde =
      (∏ i : Fin K, (1 + xTilde i)) / (∏ i : Fin K, (xTilde i) ^ zfCondExp xTilde i) := by rfl

/-- Strict positivity `0 < zfCondCoeff xTilde` when `∀ i, 0 < xTilde i`. -/
theorem zfCondCoeff_pos {K : ℕ} {xTilde : Fin K → ℝ} (hxt : ∀ i, 0 < xTilde i) :
    0 < zfCondCoeff xTilde := by
  rw [zfCondCoeff_def]
  exact div_pos (Finset.prod_pos fun i _ ↦ by have := hxt i; positivity)
    (Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hxt i) _)

/-- Posynomial numerator product $W(\mathbf{x}) = \prod_{i \in \mathcal{K}} (1 + x_i)$
(`eq. (42)`). -/
def zfProdFun {K : ℕ} (x : Fin K → ℝ) : ℝ := ∏ i : Fin K, (1 + x i)

/-- Definitional unfolding of `zfProdFun`. -/
theorem zfProdFun_def {K : ℕ} (x : Fin K → ℝ) :
    zfProdFun x = ∏ i : Fin K, (1 + x i) := by rfl

/-- Strict positivity `0 < zfProdFun x` when `∀ i, 0 ≤ x i`. -/
theorem zfProdFun_pos {K : ℕ} {x : Fin K → ℝ} (hx : ∀ i, 0 ≤ x i) : 0 < zfProdFun x := by
  rw [zfProdFun_def]; exact Finset.prod_pos fun i _ ↦ by linarith [hx i]

/-- Best local monomial approximation $Y(\mathbf{x}) = \lambda \prod_i x_i^{\tau_i}$
(`eq. (42)`). -/
def zfProdMonomial {K : ℕ} (xTilde x : Fin K → ℝ) : ℝ :=
  zfCondCoeff xTilde * ∏ i : Fin K, (x i) ^ zfCondExp xTilde i

/-- Definitional unfolding of `zfProdMonomial`. -/
theorem zfProdMonomial_def {K : ℕ} (xTilde x : Fin K → ℝ) :
    zfProdMonomial xTilde x = zfCondCoeff xTilde * ∏ i : Fin K, (x i) ^ zfCondExp xTilde i := by
  rfl

/-- Factorwise representation of `zfProdMonomial xTilde x` for `xTilde > 0` and `x ≥ 0`. -/
theorem zfProdMonomial_eq_prod {K : ℕ} {xTilde x : Fin K → ℝ}
    (hxt : ∀ i, 0 < xTilde i) (hx : ∀ i, 0 ≤ x i) :
    zfProdMonomial xTilde x =
      ∏ i : Fin K, ((1 + xTilde i) * (x i / xTilde i) ^ zfCondExp xTilde i) := by
  rw [zfProdMonomial_def, zfCondCoeff_def, div_mul_eq_mul_div, ← Finset.prod_mul_distrib,
    ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [Real.div_rpow (hx i) (hxt i).le, mul_div_assoc']

/-- Strict positivity `0 < zfProdMonomial xTilde x` when `∀ i, 0 < xTilde i` and `∀ i, 0 < x i`.
-/
theorem zfProdMonomial_pos {K : ℕ} {xTilde x : Fin K → ℝ}
    (hxt : ∀ i, 0 < xTilde i) (hx : ∀ i, 0 < x i) : 0 < zfProdMonomial xTilde x := by
  rw [zfProdMonomial_def]
  exact mul_pos (zfCondCoeff_pos hxt) (Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hx i) _)

/-- Nonnegativity `0 ≤ zfProdMonomial xTilde x` when `∀ i, 0 < xTilde i` and `∀ i, 0 ≤ x i`. -/
theorem zfProdMonomial_nonneg {K : ℕ} {xTilde x : Fin K → ℝ}
    (hxt : ∀ i, 0 < xTilde i) (hx : ∀ i, 0 ≤ x i) : 0 ≤ zfProdMonomial xTilde x := by
  rw [zfProdMonomial_def]
  exact mul_nonneg (zfCondCoeff_pos hxt).le
    (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hx i) _)

/-- **Lemma 5** (`Massive_MIMO_URLLC.tex:1016-1025`): for `0 < x̃` and `0 < x` with
`τ = x̃ / (1 + x̃)`, `(1 + x̃) / x̃ ^ τ ≤ (1 + x) / x ^ τ`. -/
theorem one_add_div_rpow_ge_self {xTilde x : ℝ} (hxt : 0 < xTilde) (hx : 0 < x) :
    (1 + xTilde) / xTilde ^ (xTilde / (1 + xTilde)) ≤ (1 + x) / x ^ (xTilde / (1 + xTilde)) := by
  set τ := xTilde / (1 + xTilde)
  have hle := logOneAddApprox_le_log_one_add hxt hx
  rw [logOneAddApprox_def, logOneAddApproxCoeff_def, logOneAddApproxConst_def] at hle
  have hexp := Real.exp_le_exp.mpr hle
  rw [Real.exp_log (by positivity), Real.exp_add, Real.exp_sub, Real.exp_log (by positivity),
    mul_comm τ (Real.log x), mul_comm τ (Real.log xTilde),
    ← Real.rpow_def_of_pos hx, ← Real.rpow_def_of_pos hxt] at hexp
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hx τ)]
  exact (mul_comm _ _).trans_le hexp

/-- Equality characterization in **Lemma 5**: `(1 + x̃) / x̃ ^ τ = (1 + x) / x ^ τ ↔ x = x̃`. -/
theorem one_add_div_rpow_eq_iff {xTilde x : ℝ} (hxt : 0 < xTilde) (hx : 0 < x) :
    (1 + xTilde) / xTilde ^ (xTilde / (1 + xTilde)) = (1 + x) / x ^ (xTilde / (1 + xTilde)) ↔
      x = xTilde := by
  set τ := xTilde / (1 + xTilde)
  have hL : (1 + xTilde) / xTilde ^ τ = (1 + x) / x ^ τ ↔
      (1 + xTilde) / xTilde ^ τ * x ^ τ = 1 + x := eq_div_iff (Real.rpow_pos_of_pos hx τ).ne'
  have hR : logOneAddApprox xTilde x = Real.log (1 + x) ↔
      (1 + xTilde) / xTilde ^ τ * x ^ τ = 1 + x := by
    rw [← Real.exp_injective.eq_iff, Real.exp_log (by positivity), logOneAddApprox_def,
      logOneAddApproxCoeff_def, logOneAddApproxConst_def, Real.exp_add, Real.exp_sub,
      Real.exp_log (by positivity), mul_comm τ (Real.log x), mul_comm τ (Real.log xTilde),
      ← Real.rpow_def_of_pos hx, ← Real.rpow_def_of_pos hxt, mul_comm (x ^ τ)]
  exact hL.trans (hR.symm.trans (logOneAddApprox_eq_log_one_add_iff hxt hx))

/-- Division-free form of **Lemma 5**: `(1 + x̃) * (x / x̃) ^ τ ≤ 1 + x` for `0 < x̃` and
`0 ≤ x`. -/
theorem one_add_mul_div_rpow_le {xTilde x : ℝ} (hxt : 0 < xTilde) (hx : 0 ≤ x) :
    (1 + xTilde) * (x / xTilde) ^ (xTilde / (1 + xTilde)) ≤ 1 + x := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · have hτ : xTilde / (1 + xTilde) ≠ 0 := (div_pos hxt (by positivity)).ne'
    simp [zero_div, Real.zero_rpow hτ]
  · rw [Real.div_rpow hx hxt.le, ← mul_div_assoc, mul_div_right_comm]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hxpos _)).mp (one_add_div_rpow_ge_self hxt hxpos)

/-- Link to `Optimization.condensedApprox`: condensing `1 + x` via
`Optimization.twoCoordMonomial` at `![1, x̃]` yields `(1 + x̃) * (x / x̃) ^ (x̃ / (1 + x̃))`. -/
theorem condensedApprox_twoCoordMonomial_one_add {xTilde x : ℝ} (hxt : 0 < xTilde) (hx : 0 ≤ x) :
    Optimization.condensedApprox Optimization.twoCoordMonomial ![1, xTilde] ![1, x] =
      (1 + xTilde) * (x / xTilde) ^ (xTilde / (1 + xTilde)) := by
  have h1x : 0 < 1 + xTilde := by positivity
  have hw0 : Optimization.condensationWeight
      (fun l : Fin 2 ↦ Optimization.twoCoordMonomial l ![1, xTilde]) 0 = 1 / (1 + xTilde) := by
    simp [Optimization.condensationWeight_apply, Fin.sum_univ_two]
  have hw1 : Optimization.condensationWeight
      (fun l : Fin 2 ↦ Optimization.twoCoordMonomial l ![1, xTilde]) 1 = xTilde / (1 + xTilde) := by
    simp [Optimization.condensationWeight_apply, Fin.sum_univ_two]
  rw [Optimization.condensedApprox_def, Optimization.condensedSum_def, Fin.prod_univ_two, hw0, hw1]
  simp only [Optimization.twoCoordMonomial_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_div, inv_inv]
  rw [show x / (xTilde / (1 + xTilde)) = (x / xTilde) * (1 + xTilde) by
      field_simp [hxt.ne', h1x.ne'], Real.mul_rpow (div_nonneg hx hxt.le) h1x.le]
  calc
    (1 + xTilde) ^ (1 + xTilde)⁻¹ * ((x / xTilde) ^ (xTilde / (1 + xTilde)) *
        (1 + xTilde) ^ (xTilde / (1 + xTilde)))
        = ((1 + xTilde) ^ (1 + xTilde)⁻¹ * (1 + xTilde) ^ (xTilde / (1 + xTilde))) *
            (x / xTilde) ^ (xTilde / (1 + xTilde)) := by ring
    _ = (1 + xTilde) ^ ((1 + xTilde)⁻¹ + xTilde / (1 + xTilde)) *
            (x / xTilde) ^ (xTilde / (1 + xTilde)) := by rw [← Real.rpow_add h1x]
    _ = (1 + xTilde) * (x / xTilde) ^ (xTilde / (1 + xTilde)) := by
        rw [show (1 + xTilde)⁻¹ + xTilde / (1 + xTilde) = 1 by field_simp [h1x.ne'], Real.rpow_one]

/-- Representation of `zfProdMonomial` as a product of `Optimization.condensedApprox` factors. -/
theorem zfProdMonomial_eq_prod_condensedApprox {K : ℕ} {xTilde x : Fin K → ℝ}
    (hxt : ∀ i, 0 < xTilde i) (hx : ∀ i, 0 ≤ x i) :
    zfProdMonomial xTilde x =
      ∏ i : Fin K, Optimization.condensedApprox Optimization.twoCoordMonomial
        ![1, xTilde i] ![1, x i] := by
  rw [zfProdMonomial_eq_prod hxt hx]
  exact Finset.prod_congr rfl fun i _ ↦
    (condensedApprox_twoCoordMonomial_one_add (hxt i) (hx i)).symm

/-- **Theorem 3 (Lower Bound, `eq. (42)`)**: `zfProdMonomial x̃ x ≤ zfProdFun x` for `x̃ > 0`,
`x ≥ 0`. -/
theorem zfProdMonomial_le_zfProdFun {K : ℕ} {xTilde x : Fin K → ℝ}
    (hxt : ∀ i, 0 < xTilde i) (hx : ∀ i, 0 ≤ x i) :
    zfProdMonomial xTilde x ≤ zfProdFun x := by
  rw [zfProdMonomial_eq_prod hxt hx, zfProdFun_def]
  exact prod_le_prod_nonneg Finset.univ
    (fun i _ ↦ by have := hx i; have := hxt i; positivity)
    fun i _ ↦ one_add_mul_div_rpow_le (hxt i) (hx i)

/-- **Theorem 3 (Equality Case)**: for `x̃ > 0` and `x > 0`, `zfProdMonomial x̃ x = zfProdFun x ↔
x = x̃`. -/
theorem zfProdMonomial_eq_zfProdFun_iff {K : ℕ} {xTilde x : Fin K → ℝ}
    (hxt : ∀ i, 0 < xTilde i) (hx : ∀ i, 0 < x i) :
    zfProdMonomial xTilde x = zfProdFun x ↔ x = xTilde := by
  let f : Fin K → ℝ := fun i ↦ (1 + xTilde i) * (x i / xTilde i) ^ zfCondExp xTilde i
  let g : Fin K → ℝ := fun i ↦ 1 + x i
  have hf_pos : ∀ i, 0 < f i := fun i ↦
    mul_pos (by linarith [hxt i]) (Real.rpow_pos_of_pos (div_pos (hx i) (hxt i)) _)
  have hle : ∀ i, f i ≤ g i := fun i ↦ one_add_mul_div_rpow_le (hxt i) (hx i).le
  have heq_iff : ∀ i, f i = g i ↔ x i = xTilde i := fun i ↦ by
    have hdiv : f i = (1 + xTilde i) / (xTilde i) ^ zfCondExp xTilde i *
        (x i) ^ zfCondExp xTilde i := by
      dsimp [f]; rw [Real.div_rpow (hx i).le (hxt i).le, ← mul_div_assoc, mul_div_right_comm]
    rw [hdiv, ← eq_div_iff (Real.rpow_pos_of_pos (hx i) _).ne']
    exact one_add_div_rpow_eq_iff (hxt i) (hx i)
  rw [zfProdMonomial_eq_prod hxt (fun i ↦ (hx i).le), zfProdFun_def]
  refine ⟨fun hprod ↦ funext fun i₀ ↦ ?_, fun heq ↦ ?_⟩
  · rw [← heq_iff i₀]; by_contra hne
    have hrest : ∏ j ∈ Finset.univ.erase i₀, f j ≤ ∏ j ∈ Finset.univ.erase i₀, g j :=
      prod_le_prod_nonneg (Finset.univ.erase i₀) (fun j _ ↦ (hf_pos j).le) fun j _ ↦ hle j
    have hmul : f i₀ * ∏ j ∈ Finset.univ.erase i₀, f j <
        g i₀ * ∏ j ∈ Finset.univ.erase i₀, g j :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_right (lt_of_le_of_ne (hle i₀) hne)
          (Finset.prod_pos fun j _ ↦ hf_pos j))
        (mul_le_mul_of_nonneg_left hrest (by linarith [hx i₀]))
    rw [Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i₀),
      Finset.mul_prod_erase Finset.univ g (Finset.mem_univ i₀)] at hmul
    exact hmul.ne hprod
  · subst heq; exact Finset.prod_congr rfl fun i _ ↦ by simp [(hxt i).ne']

/-- **Theorem 3 (Value Agreement, `eq. (44)`)**: `zfProdMonomial x̃ x̃ = zfProdFun x̃` for `x̃ > 0`.
-/
theorem zfProdMonomial_self {K : ℕ} {xTilde : Fin K → ℝ} (hxt : ∀ i, 0 < xTilde i) :
    zfProdMonomial xTilde xTilde = zfProdFun xTilde :=
  (zfProdMonomial_eq_zfProdFun_iff hxt hxt).mpr rfl

/-- Partial derivative of `zfProdFun` along coordinate `i` (Appendix E, `eq. (71)`). -/
theorem hasDerivAt_zfProdFun_coord {K : ℕ} (x : Fin K → ℝ) (i : Fin K) :
    HasDerivAt (fun t ↦ zfProdFun (Function.update x i t))
      (∏ j ∈ Finset.univ.erase i, (1 + x j)) (x i) := by
  have heq : (fun t ↦ zfProdFun (Function.update x i t)) =
      fun t ↦ (1 + t) * ∏ j ∈ Finset.univ.erase i, (1 + x j) := by
    ext t; rw [zfProdFun_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [Function.update_self]; congr 1
    exact Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [heq]
  simpa using ((hasDerivAt_id' (x i)).const_add (1 : ℝ)).mul_const
    (∏ j ∈ Finset.univ.erase i, (1 + x j))

/-- Partial derivative of `zfProdMonomial x̃` along coordinate `i` at `x̃`
(Appendix E, `eqs. (71)–(72)`). -/
theorem hasDerivAt_zfProdMonomial_coord {K : ℕ} {xTilde : Fin K → ℝ}
    (hxt : ∀ j, 0 < xTilde j) (i : Fin K) :
    HasDerivAt (fun t ↦ zfProdMonomial xTilde (Function.update xTilde i t))
      (∏ j ∈ Finset.univ.erase i, (1 + xTilde j)) (xTilde i) := by
  set c := zfCondCoeff xTilde * ∏ j ∈ Finset.univ.erase i, (xTilde j) ^ zfCondExp xTilde j
  have heq : (fun t ↦ zfProdMonomial xTilde (Function.update xTilde i t)) =
      fun t ↦ c * t ^ zfCondExp xTilde i := by
    ext t; rw [zfProdMonomial_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [Function.update_self]
    have hprod : ∏ j ∈ Finset.univ.erase i, (Function.update xTilde i t j) ^ zfCondExp xTilde j =
        ∏ j ∈ Finset.univ.erase i, (xTilde j) ^ zfCondExp xTilde j :=
      Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hprod]; dsimp [c]; ring
  rw [heq]
  refine ((Real.hasDerivAt_rpow_const (p := zfCondExp xTilde i)
    (Or.inl (hxt i).ne')).const_mul c).congr_deriv ?_
  have hsplit : zfProdFun xTilde = (1 + xTilde i) * ∏ j ∈ Finset.univ.erase i, (1 + xTilde j) :=
    (Finset.mul_prod_erase Finset.univ (fun j ↦ 1 + xTilde j) (Finset.mem_univ i)).symm
  have hself : c * (xTilde i) ^ zfCondExp xTilde i = zfProdFun xTilde := by
    rw [← zfProdMonomial_self hxt, zfProdMonomial_def,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    dsimp [c]; ring
  have hpow : (xTilde i) ^ (zfCondExp xTilde i - 1) =
      (xTilde i) ^ zfCondExp xTilde i * (xTilde i)⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add (hxt i), Real.rpow_neg_one]
  rw [hpow, zfCondExp_apply]
  have h1x : 1 + xTilde i ≠ 0 := by linarith [hxt i]
  calc
    c * (xTilde i / (1 + xTilde i) * ((xTilde i) ^ zfCondExp xTilde i * (xTilde i)⁻¹))
        = (c * (xTilde i) ^ zfCondExp xTilde i) * (xTilde i * (xTilde i)⁻¹) / (1 + xTilde i) := by
          ring
    _ = zfProdFun xTilde / (1 + xTilde i) := by rw [hself, mul_inv_cancel₀ (hxt i).ne', mul_one]
    _ = ∏ j ∈ Finset.univ.erase i, (1 + xTilde j) := by rw [hsplit, mul_div_cancel_left₀ _ h1x]

/-- Common Fréchet derivative linear map $\nabla W(\mathbf{x}) = \nabla Y(\mathbf{x})$. -/
def zfProdGradMap {K : ℕ} (x : Fin K → ℝ) : (Fin K → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin K, (∏ j ∈ Finset.univ.erase i, (1 + x j)) •
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) i

/-- Definitional unfolding of `zfProdGradMap`. -/
theorem zfProdGradMap_def {K : ℕ} (x : Fin K → ℝ) :
    zfProdGradMap x = ∑ i : Fin K, (∏ j ∈ Finset.univ.erase i, (1 + x j)) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) i := by rfl

/-- Evaluation of `zfProdGradMap` at a tangent vector `h`. -/
@[simp] theorem zfProdGradMap_apply {K : ℕ} (x h : Fin K → ℝ) :
    zfProdGradMap x h = ∑ i : Fin K, (∏ j ∈ Finset.univ.erase i, (1 + x j)) * h i := by
  rw [zfProdGradMap_def]; simp [smul_eq_mul]

/-- Fréchet differentiability of `zfProdFun` on `Fin K → ℝ`. -/
theorem hasFDerivAt_zfProdFun {K : ℕ} (x : Fin K → ℝ) :
    HasFDerivAt zfProdFun (zfProdGradMap x) x := by
  have hprod : HasFDerivAt (fun y : Fin K → ℝ ↦ ∏ i : Fin K, (1 + y i))
      (∑ i : Fin K, (∏ j ∈ Finset.univ.erase i, (1 + x j)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) i) x :=
    HasFDerivAt.finsetProd fun i _ ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) i).hasFDerivAt.const_add 1
  exact hprod.congr_fderiv (zfProdGradMap_def x).symm

/-- Fréchet differentiability of `zfProdMonomial x̃` at `x̃` with matching derivative. -/
theorem hasFDerivAt_zfProdMonomial_self {K : ℕ} {xTilde : Fin K → ℝ} (hxt : ∀ i, 0 < xTilde i) :
    HasFDerivAt (zfProdMonomial xTilde) (zfProdGradMap xTilde) xTilde := by
  have hprod : HasFDerivAt (fun y : Fin K → ℝ ↦ ∏ i : Fin K, (y i) ^ zfCondExp xTilde i)
      (∑ i : Fin K, (∏ j ∈ Finset.univ.erase i, (xTilde j) ^ zfCondExp xTilde j) •
        ((zfCondExp xTilde i * (xTilde i) ^ (zfCondExp xTilde i - 1)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) i)) xTilde :=
    HasFDerivAt.finsetProd fun i _ ↦ by
      simpa only [Function.comp_def, ContinuousLinearMap.proj_apply] using
        (Real.hasDerivAt_rpow_const (Or.inl (hxt i).ne')).comp_hasFDerivAt xTilde
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) i).hasFDerivAt
  refine (hprod.const_mul (zfCondCoeff xTilde)).congr_fderiv ?_
  ext h; rw [zfProdGradMap_apply]
  simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
    ContinuousLinearMap.proj_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsplit : zfProdFun xTilde = (1 + xTilde i) * ∏ j ∈ Finset.univ.erase i, (1 + xTilde j) :=
    (Finset.mul_prod_erase Finset.univ (fun j ↦ 1 + xTilde j) (Finset.mem_univ i)).symm
  have hself : zfCondCoeff xTilde * (xTilde i) ^ zfCondExp xTilde i *
      ∏ j ∈ Finset.univ.erase i, (xTilde j) ^ zfCondExp xTilde j = zfProdFun xTilde := by
    rw [← zfProdMonomial_self hxt, zfProdMonomial_def,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    ring
  have hpow : (xTilde i) ^ (zfCondExp xTilde i - 1) =
      (xTilde i) ^ zfCondExp xTilde i * (xTilde i)⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add (hxt i), Real.rpow_neg_one]
  rw [hpow]; have h1x : 1 + xTilde i ≠ 0 := by linarith [hxt i]
  calc
    zfCondCoeff xTilde * ((∏ j ∈ Finset.univ.erase i, (xTilde j) ^ zfCondExp xTilde j) *
        (zfCondExp xTilde i * ((xTilde i) ^ zfCondExp xTilde i * (xTilde i)⁻¹) * h i))
        = (zfCondCoeff xTilde * (xTilde i) ^ zfCondExp xTilde i *
            ∏ j ∈ Finset.univ.erase i, (xTilde j) ^ zfCondExp xTilde j) *
            (zfCondExp xTilde i * (xTilde i)⁻¹) * h i := by ring
    _ = zfProdFun xTilde * (xTilde i / (1 + xTilde i) * (xTilde i)⁻¹) * h i := by
        rw [hself, zfCondExp_apply]
    _ = (zfProdFun xTilde / (1 + xTilde i)) * (xTilde i * (xTilde i)⁻¹) * h i := by ring
    _ = (∏ j ∈ Finset.univ.erase i, (1 + xTilde j)) * h i := by
        rw [mul_inv_cancel₀ (hxt i).ne', mul_one, hsplit, mul_div_cancel_left₀ _ h1x]

/-- **Theorem 3 (Gradient Agreement, `eq. (44)`)**: `zfProdFun` and `zfProdMonomial x̃` share the
exact same Fréchet derivative at `x̃` when `∀ i, 0 < x̃ i`. -/
theorem hasFDerivAt_zfProdMonomial_eq {K : ℕ} {xTilde : Fin K → ℝ} (hxt : ∀ i, 0 < xTilde i) :
    HasFDerivAt zfProdFun (zfProdGradMap xTilde) xTilde ∧
      HasFDerivAt (zfProdMonomial xTilde) (zfProdGradMap xTilde) xTilde ∧
      fderiv ℝ (zfProdMonomial xTilde) xTilde = fderiv ℝ zfProdFun xTilde :=
  ⟨hasFDerivAt_zfProdFun xTilde, hasFDerivAt_zfProdMonomial_self hxt,
    (hasFDerivAt_zfProdMonomial_self hxt).fderiv.trans (hasFDerivAt_zfProdFun xTilde).fderiv.symm⟩

/-! ### 3. Condensed ZF SINR Constraint `(46)`, Invariance `(48)`–`(51)`, and GP Posynomial -/

/-- Argument vector $x_i = \alpha_i K p_i^p$ passed into Theorem 3 in eqs. `(45)`–`(46)`. -/
def zfPilotProdArg (K : ℕ) (α pP : Fin K → ℝ) (i : Fin K) : ℝ := α i * (K : ℝ) * pP i

/-- Definitional unfolding of `zfPilotProdArg`. -/
theorem zfPilotProdArg_def (K : ℕ) (α pP : Fin K → ℝ) :
    zfPilotProdArg K α pP = fun i ↦ α i * (K : ℝ) * pP i := by rfl

/-- Pointwise evaluation of `zfPilotProdArg`. -/
@[simp] theorem zfPilotProdArg_apply (K : ℕ) (α pP : Fin K → ℝ) (i : Fin K) :
    zfPilotProdArg K α pP i = α i * (K : ℝ) * pP i := by rfl

/-- Strict positivity of `zfPilotProdArg` when `0 < K`, `0 < α i`, `0 < pP i`. -/
theorem zfPilotProdArg_pos {K : ℕ} (hK : 0 < K) {α pP : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) (hpP : ∀ i, 0 < pP i) (i : Fin K) :
    0 < zfPilotProdArg K α pP i := by
  rw [zfPilotProdArg_apply]; have := hα i; have := hpP i; positivity

/-- Condensed ZF SINR inequality `(46)` (`:599-603`) anchored at `pPTilde`. -/
def zfCondSinrBound (K M : ℕ) (α pP pD χ pPTilde : Fin K → ℝ) (k : Fin K) : Prop :=
  χ k * (1 + α k * (K : ℝ) * pP k) *
      (∑ i : Fin K, pD i * α i * ∏ j ∈ Finset.univ.erase i, (1 + α j * (K : ℝ) * pP j) +
        ∏ i : Fin K, (1 + α i * (K : ℝ) * pP i)) ≤
    ((M : ℝ) - (K : ℝ)) * α k ^ 2 * (K : ℝ) * pP k * pD k *
      zfProdMonomial (zfPilotProdArg K α pPTilde) (zfPilotProdArg K α pP)

/-- Definitional unfolding of `zfCondSinrBound`. -/
theorem zfCondSinrBound_def (K M : ℕ) (α pP pD χ pPTilde : Fin K → ℝ) (k : Fin K) :
    zfCondSinrBound K M α pP pD χ pPTilde k =
      (χ k * (1 + α k * (K : ℝ) * pP k) *
          (∑ i : Fin K, pD i * α i * ∏ j ∈ Finset.univ.erase i, (1 + α j * (K : ℝ) * pP j) +
            ∏ i : Fin K, (1 + α i * (K : ℝ) * pP i)) ≤
        ((M : ℝ) - (K : ℝ)) * α k ^ 2 * (K : ℝ) * pP k * pD k *
          zfProdMonomial (zfPilotProdArg K α pPTilde) (zfPilotProdArg K α pP)) := by rfl

/-- Equational characterization of `zfCondSinrBound`. -/
@[simp] theorem zfCondSinrBound_iff (K M : ℕ) (α pP pD χ pPTilde : Fin K → ℝ) (k : Fin K) :
    zfCondSinrBound K M α pP pD χ pPTilde k ↔
      χ k * (1 + α k * (K : ℝ) * pP k) *
          (∑ i : Fin K, pD i * α i * ∏ j ∈ Finset.univ.erase i, (1 + α j * (K : ℝ) * pP j) +
            ∏ i : Fin K, (1 + α i * (K : ℝ) * pP i)) ≤
        ((M : ℝ) - (K : ℝ)) * α k ^ 2 * (K : ℝ) * pP k * pD k *
          zfProdMonomial (zfPilotProdArg K α pPTilde) (zfPilotProdArg K α pP) := Iff.rfl

private theorem zfCondSinrBound_denom_pos {K : ℕ} {α pP pD : Fin K → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hpP : ∀ i, 0 ≤ pP i) (hpD : ∀ i, 0 ≤ pD i) (k : Fin K) :
    0 < (1 + α k * (K : ℝ) * pP k) *
      (∑ i : Fin K, pD i * α i * ∏ j ∈ Finset.univ.erase i, (1 + α j * (K : ℝ) * pP j) +
        ∏ i : Fin K, (1 + α i * (K : ℝ) * pP i)) := by
  have h1 : ∀ i, 0 < 1 + α i * (K : ℝ) * pP i := fun i ↦ by
    have := hα i; have := hpP i; positivity
  have hprod : 0 < ∏ i : Fin K, (1 + α i * (K : ℝ) * pP i) := Finset.prod_pos fun i _ ↦ h1 i
  have hsum : 0 ≤ ∑ i : Fin K, pD i * α i * ∏ j ∈ Finset.univ.erase i, (1 + α j * (K : ℝ) * pP j) :=
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (mul_nonneg (hpD i) (hα i)) (Finset.prod_nonneg fun j _ ↦ (h1 j).le)
  exact mul_pos (h1 k) (add_pos_of_nonneg_of_pos hsum hprod)

/-- Soundness of condensed constraint `(46)`: `zfCondSinrBound` implies `χ k ≤ zfEffSinr`. -/
theorem zfEffSinr_ge_of_zfCondSinrBound {K M : ℕ} (hK : 0 < K) (hKM : K < M)
    {α pP pD χ pPTilde : Fin K → ℝ} (hα : ∀ i, 0 < α i) (hpPTilde : ∀ i, 0 < pPTilde i)
    (hpP : ∀ i, 0 < pP i) (hpD : ∀ i, 0 < pD i) {k : Fin K}
    (hbound : zfCondSinrBound K M α pP pD χ pPTilde k) :
    χ k ≤ zfEffSinr K M α pP pD k := by
  have hden := zfCondSinrBound_denom_pos (fun i ↦ (hα i).le) (fun i ↦ (hpP i).le)
    (fun i ↦ (hpD i).le) k
  have hmono := zfProdMonomial_le_zfProdFun (zfPilotProdArg_pos hK hα hpPTilde)
    (fun i ↦ (zfPilotProdArg_pos hK hα hpP i).le)
  have hMK : (0 : ℝ) < (M : ℝ) - (K : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hKM)
  have hcoeff : 0 ≤ ((M : ℝ) - (K : ℝ)) * α k ^ 2 * (K : ℝ) * pP k * pD k := by
    have := hα k; have := hpP k; have := hpD k; positivity
  rw [zfEffSinr_eq_prod (fun i ↦ (hα i).le) (fun i ↦ (hpP i).le) k, le_div_iff₀ hden,
    ← mul_assoc]
  refine ((zfCondSinrBound_iff _ _ _ _ _ _ _ _).mp hbound).trans ?_
  exact mul_le_mul_of_nonneg_left (by simpa [zfProdFun_def, zfPilotProdArg_apply] using hmono)
    hcoeff

/-- Equivalence at self-anchor `pPTilde = pP`: `zfCondSinrBound` iff `χ k ≤ zfEffSinr`. -/
theorem zfCondSinrBound_self_iff {K M : ℕ} (hK : 0 < K) {α pP pD χ : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) (hpP : ∀ i, 0 < pP i) (hpD : ∀ i, 0 ≤ pD i) (k : Fin K) :
    zfCondSinrBound K M α pP pD χ pP k ↔ χ k ≤ zfEffSinr K M α pP pD k := by
  have hden := zfCondSinrBound_denom_pos (fun i ↦ (hα i).le) (fun i ↦ (hpP i).le) hpD k
  rw [zfCondSinrBound_iff, zfProdMonomial_self (zfPilotProdArg_pos hK hα hpP), zfProdFun_def]
  simp_rw [zfPilotProdArg_apply]
  rw [zfEffSinr_eq_prod (fun i ↦ (hα i).le) (fun i ↦ (hpP i).le) k, le_div_iff₀ hden, ← mul_assoc]

/-- Direct feasibility invariance for `(46)` (`eqs. (48)–(51)`, `:646-669`). -/
theorem zfCondSinrBound_self_of_zfCondSinrBound {K M : ℕ} (hK : 0 < K) (hKM : K < M)
    {α pP pD χ pPTilde : Fin K → ℝ} (hα : ∀ i, 0 < α i) (hpPTilde : ∀ i, 0 < pPTilde i)
    (hpP : ∀ i, 0 < pP i) (hpD : ∀ i, 0 ≤ pD i) {k : Fin K}
    (hbound : zfCondSinrBound K M α pP pD χ pPTilde k) :
    zfCondSinrBound K M α pP pD χ pP k := by
  have hMK : (0 : ℝ) < (M : ℝ) - (K : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hKM)
  have hcoeff : 0 ≤ ((M : ℝ) - (K : ℝ)) * α k ^ 2 * (K : ℝ) * pP k * pD k := by
    have := hα k; have := hpP k; have := hpD k; positivity
  have h41 : zfProdMonomial (zfPilotProdArg K α pPTilde) (zfPilotProdArg K α pP) ≤
      zfProdFun (zfPilotProdArg K α pP) :=
    zfProdMonomial_le_zfProdFun (zfPilotProdArg_pos hK hα hpPTilde)
      (fun i ↦ (zfPilotProdArg_pos hK hα hpP i).le)
  have h42 := h41.trans_eq (zfProdMonomial_self (zfPilotProdArg_pos hK hα hpP)).symm
  exact ((zfCondSinrBound_iff _ _ _ _ _ _ _ _).mp hbound).trans
    (mul_le_mul_of_nonneg_left h42 hcoeff)

/-- Combined decision variable index type `(χ, pP, pD)` for ZF GP subproblem `(47)`. -/
abbrev ZfVarIdx (K : ℕ) : Type := Fin K ⊕ (Fin K ⊕ Fin K)

/-- Packing `(χ, pP, pD)` into a vector on `ZfVarIdx K`. -/
def zfPack {K : ℕ} (χ pP pD : Fin K → ℝ) : ZfVarIdx K → ℝ
  | .inl k => χ k
  | .inr (.inl k) => pP k
  | .inr (.inr k) => pD k

/-- Definitional unfolding of `zfPack`. -/
theorem zfPack_def {K : ℕ} (χ pP pD : Fin K → ℝ) :
    zfPack χ pP pD = fun v ↦ match v with
      | .inl k => χ k
      | .inr (.inl k) => pP k
      | .inr (.inr k) => pD k := by rfl

/-- Evaluation of `zfPack` on auxiliary SINR coordinates `χ`. -/
@[simp] theorem zfPack_inl {K : ℕ} (χ pP pD : Fin K → ℝ) (k : Fin K) :
    zfPack χ pP pD (.inl k) = χ k := by rw [zfPack_def]

/-- Evaluation of `zfPack` on pilot power coordinates `pP`. -/
@[simp] theorem zfPack_inr_inl {K : ℕ} (χ pP pD : Fin K → ℝ) (k : Fin K) :
    zfPack χ pP pD (.inr (.inl k)) = pP k := by rw [zfPack_def]

/-- Evaluation of `zfPack` on payload power coordinates `pD`. -/
@[simp] theorem zfPack_inr_inr {K : ℕ} (χ pP pD : Fin K → ℝ) (k : Fin K) :
    zfPack χ pP pD (.inr (.inr k)) = pD k := by rw [zfPack_def]

/-- Unpacking identity for `zfPack`. -/
theorem zfPack_unpack {K : ℕ} (z : ZfVarIdx K → ℝ) :
    zfPack (fun k ↦ z (.inl k)) (fun k ↦ z (.inr (.inl k))) (fun k ↦ z (.inr (.inr k))) = z := by
  ext v; rcases v with k | (k | k) <;> simp

/-- Orthant membership equivalence for `zfPack χ pP pD`. -/
theorem zfPack_mem_positiveOrthant_iff {K : ℕ} (χ pP pD : Fin K → ℝ) :
    zfPack χ pP pD ∈ Optimization.positiveOrthant (ZfVarIdx K) ↔
      (∀ k, 0 < χ k) ∧ (∀ k, 0 < pP k) ∧ (∀ k, 0 < pD k) := by
  rw [Optimization.mem_positiveOrthant_iff]
  refine ⟨fun h ↦ ⟨fun k ↦ by simpa using h (.inl k),
      fun k ↦ by simpa using h (.inr (.inl k)), fun k ↦ by simpa using h (.inr (.inr k))⟩,
    fun ⟨h1, h2, h3⟩ v ↦ ?_⟩
  rcases v with k | (k | k) <;> simp [h1, h2, h3]

/-- Monomial index type for the expanded posynomial LHS of `(46)`. -/
abbrev ZfSinrIneqTermIdx (K : ℕ) : Type :=
  (Fin 2 × Σ i : Fin K, ↥((Finset.univ.erase i).powerset)) ⊕ (Fin 2 × Finset (Fin K))

private def zfSinrRhsMonomial (K M : ℕ) (hK : 0 < K) (hKM : K < M)
    (α : Fin K → ℝ) (hα : ∀ i, 0 < α i) (pPTilde : Fin K → ℝ) (hpPTilde : ∀ i, 0 < pPTilde i)
    (k : Fin K) : Optimization.Monomial (ZfVarIdx K) where
  coeff := ((M : ℝ) - (K : ℝ)) * α k ^ 2 * (K : ℝ) *
    zfCondCoeff (zfPilotProdArg K α pPTilde) *
    ∏ j : Fin K, (α j * (K : ℝ)) ^ zfCondExp (zfPilotProdArg K α pPTilde) j
  coeff_pos := by
    have hMK : (0 : ℝ) < (M : ℝ) - (K : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hKM)
    have hc := zfCondCoeff_pos (zfPilotProdArg_pos hK hα hpPTilde)
    have hprod : 0 < ∏ j : Fin K, (α j * (K : ℝ)) ^ zfCondExp (zfPilotProdArg K α pPTilde) j :=
      Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (mul_pos (hα j) (Nat.cast_pos.mpr hK)) _
    have := hα k; positivity
  exp := fun v ↦ match v with
    | .inl _ => 0
    | .inr (.inl j) => zfCondExp (zfPilotProdArg K α pPTilde) j + (if j = k then 1 else 0)
    | .inr (.inr j) => if j = k then 1 else 0

private lemma zfSinrRhsMonomial_eval {K M : ℕ} (hK : 0 < K) (hKM : K < M)
    {α pPTilde χ pP pD : Fin K → ℝ} (hα : ∀ i, 0 < α i) (hpPTilde : ∀ i, 0 < pPTilde i)
    (hpP : ∀ i, 0 < pP i) (k : Fin K) :
    (zfSinrRhsMonomial K M hK hKM α hα pPTilde hpPTilde k).eval (zfPack χ pP pD) =
      ((M : ℝ) - (K : ℝ)) * α k ^ 2 * (K : ℝ) * pP k * pD k *
        zfProdMonomial (zfPilotProdArg K α pPTilde) (zfPilotProdArg K α pP) := by
  rw [Optimization.Monomial.eval_def, zfSinrRhsMonomial]
  simp only [Fintype.prod_sum_type, zfPack_inl, zfPack_inr_inl, zfPack_inr_inr,
    Real.rpow_zero, Finset.prod_const_one, one_mul, prod_rpow_ite_eq, Real.rpow_one]
  have hpP_split :
      ∏ j : Fin K, (pP j) ^ (zfCondExp (zfPilotProdArg K α pPTilde) j +
          (if j = k then (1 : ℝ) else 0)) =
        (∏ j : Fin K, (pP j) ^ zfCondExp (zfPilotProdArg K α pPTilde) j) * pP k := by
    have hadd : ∀ j : Fin K, (pP j) ^ (zfCondExp (zfPilotProdArg K α pPTilde) j +
        (if j = k then (1 : ℝ) else 0)) =
        (pP j) ^ zfCondExp (zfPilotProdArg K α pPTilde) j *
          (pP j) ^ (if j = k then (1 : ℝ) else 0) := fun j ↦ Real.rpow_add (hpP j) _ _
    simp_rw [hadd, Finset.prod_mul_distrib, prod_rpow_ite_eq, Real.rpow_one]
  have hprod_arg :
      (∏ j : Fin K, (α j * (K : ℝ)) ^ zfCondExp (zfPilotProdArg K α pPTilde) j) *
          (∏ j : Fin K, (pP j) ^ zfCondExp (zfPilotProdArg K α pPTilde) j) =
        ∏ j : Fin K, (zfPilotProdArg K α pP j) ^ zfCondExp (zfPilotProdArg K α pPTilde) j := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by
      rw [← Real.mul_rpow (mul_pos (hα j) (Nat.cast_pos.mpr hK)).le (hpP j).le,
        zfPilotProdArg_apply]
  rw [hpP_split, zfProdMonomial_def, ← hprod_arg]; ring

private lemma if_one_mul_pos {K : ℕ} (hK : 0 < K) {α : Fin K → ℝ} (hα : ∀ i, 0 < α i)
    (b : Fin 2) (k : Fin K) : 0 < (if b = 0 then (1 : ℝ) else α k * (K : ℝ)) := by
  split_ifs <;> [exact zero_lt_one; exact mul_pos (hα k) (Nat.cast_pos.mpr hK)]

private def zfSinrLhsMonomial (K : ℕ) (hK : 0 < K) (α : Fin K → ℝ) (hα : ∀ i, 0 < α i)
    (k : Fin K) (t : ZfSinrIneqTermIdx K) : Optimization.Monomial (ZfVarIdx K) :=
  match t with
  | .inl (b, ⟨i, ht⟩) =>
    { coeff := (if b = 0 then (1 : ℝ) else α k * (K : ℝ)) * α i * ∏ j ∈ ht.1, (α j * (K : ℝ))
      coeff_pos := mul_pos (mul_pos (if_one_mul_pos hK hα b k) (hα i))
        (Finset.prod_pos fun j _ ↦ mul_pos (hα j) (Nat.cast_pos.mpr hK))
      exp := fun v ↦ match v with
        | .inl m => if m = k then 1 else 0
        | .inr (.inl j) => (if b = 1 ∧ j = k then 1 else 0) + (if j ∈ ht.1 then 1 else 0)
        | .inr (.inr j) => if j = i then 1 else 0 }
  | .inr (b, s) =>
    { coeff := (if b = 0 then (1 : ℝ) else α k * (K : ℝ)) * ∏ j ∈ s, (α j * (K : ℝ))
      coeff_pos := mul_pos (if_one_mul_pos hK hα b k)
        (Finset.prod_pos fun j _ ↦ mul_pos (hα j) (Nat.cast_pos.mpr hK))
      exp := fun v ↦ match v with
        | .inl m => if m = k then 1 else 0
        | .inr (.inl j) => (if b = 1 ∧ j = k then 1 else 0) + (if j ∈ s then 1 else 0)
        | .inr (.inr _) => 0 }

private lemma zfSinrLhsMonomial_sum_eval {K : ℕ} (hK : 0 < K) {α χ pP pD : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) (hpP : ∀ i, 0 < pP i) (k : Fin K) :
    ∑ t : ZfSinrIneqTermIdx K, (zfSinrLhsMonomial K hK α hα k t).eval (zfPack χ pP pD) =
      χ k * (1 + α k * (K : ℝ) * pP k) *
        (∑ i : Fin K, pD i * α i * ∏ j ∈ Finset.univ.erase i, (1 + α j * (K : ℝ) * pP j) +
          ∏ i : Fin K, (1 + α i * (K : ℝ) * pP i)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Fin.sum_univ_two, Fin.sum_univ_two]
  have hpP_sum : ∀ (b : Fin 2) (s : Finset (Fin K)),
      ∏ j : Fin K, (pP j) ^ ((if b = 1 ∧ j = k then (1 : ℝ) else 0) +
          (if j ∈ s then 1 else 0)) =
        (if b = 0 then 1 else pP k) * ∏ j ∈ s, pP j := fun b s ↦ by
    have hmem : ∏ j : Fin K, (pP j) ^ (if j ∈ s then (1 : ℝ) else 0) = ∏ j ∈ s, pP j := by
      have h1 : ∀ j, (pP j) ^ (if j ∈ s then (1 : ℝ) else 0) = if j ∈ s then pP j else 1 :=
        fun j ↦ by split_ifs <;> simp
      simp_rw [h1, Finset.prod_ite_mem, Finset.univ_inter]
    have hb : ∏ j : Fin K, (pP j) ^ (if b = 1 ∧ j = k then (1 : ℝ) else 0) =
        if b = 0 then 1 else pP k := by fin_cases b <;> simp
    have hadd : ∀ j : Fin K,
        (pP j) ^ ((if b = 1 ∧ j = k then (1 : ℝ) else 0) + (if j ∈ s then 1 else 0)) =
          (pP j) ^ (if b = 1 ∧ j = k then (1 : ℝ) else 0) *
            (pP j) ^ (if j ∈ s then (1 : ℝ) else 0) := fun j ↦ Real.rpow_add (hpP j) _ _
    simp_rw [hadd, Finset.prod_mul_distrib, hb, hmem]
  have h_inl : ∀ b : Fin 2,
      ∑ x : (Σ i : Fin K, ↥((Finset.univ.erase i).powerset)),
          (zfSinrLhsMonomial K hK α hα k (.inl (b, x))).eval (zfPack χ pP pD) =
        (if b = 0 then (1 : ℝ) else α k * (K : ℝ) * pP k) * χ k *
          ∑ i : Fin K, pD i * α i * ∏ j ∈ Finset.univ.erase i, (1 + α j * (K : ℝ) * pP j) := by
    intro b; rw [Fintype.sum_sigma]
    have hterm : ∀ i : Fin K,
        ∑ ht : ↥((Finset.univ.erase i).powerset),
            (zfSinrLhsMonomial K hK α hα k (.inl (b, ⟨i, ht⟩))).eval (zfPack χ pP pD) =
          (if b = 0 then (1 : ℝ) else α k * (K : ℝ) * pP k) * χ k *
            (pD i * α i * ∏ j ∈ Finset.univ.erase i, (1 + α j * (K : ℝ) * pP j)) := by
      intro i; rw [Finset.prod_one_add]
      simp_rw [Optimization.Monomial.eval_def, zfSinrLhsMonomial, Fintype.prod_sum_type,
        zfPack_inl, zfPack_inr_inl, zfPack_inr_inr, prod_rpow_ite_eq, Real.rpow_one, hpP_sum]
      rw [Finset.sum_coe_sort ((Finset.univ.erase i).powerset)
        (fun s ↦ (if b = 0 then (1 : ℝ) else α k * (K : ℝ)) * α i * (∏ j ∈ s, α j * (K : ℝ)) *
          (χ k * ((if b = 0 then 1 else pP k) * (∏ j ∈ s, pP j) * pD i)))]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [Finset.prod_mul_distrib]; fin_cases b <;> simp <;> ring
    simp_rw [hterm, ← Finset.mul_sum]
  have h_inr : ∀ b : Fin 2,
      ∑ s : Finset (Fin K),
          (zfSinrLhsMonomial K hK α hα k (.inr (b, s))).eval (zfPack χ pP pD) =
        (if b = 0 then (1 : ℝ) else α k * (K : ℝ) * pP k) * χ k *
          ∏ i : Fin K, (1 + α i * (K : ℝ) * pP i) := by
    intro b; rw [Finset.prod_one_add, Finset.powerset_univ]
    simp_rw [Optimization.Monomial.eval_def, zfSinrLhsMonomial, Fintype.prod_sum_type,
      zfPack_inl, zfPack_inr_inl, Real.rpow_zero, Finset.prod_const_one, mul_one,
      prod_rpow_ite_eq, Real.rpow_one, hpP_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [Finset.prod_mul_distrib]; fin_cases b <;> simp <;> ring
  rw [h_inl 0, h_inl 1, h_inr 0, h_inr 1]
  simp only [Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]; ring

/-- Normalized posynomial representing condensed ZF SINR inequality `(46)` in standard GP form. -/
def zfSinrIneqPosy (K M : ℕ) (hK : 0 < K) (hKM : K < M)
    (α : Fin K → ℝ) (hα : ∀ i, 0 < α i) (pPTilde : Fin K → ℝ) (hpPTilde : ∀ i, 0 < pPTilde i)
    (k : Fin K) : Optimization.Posynomial (ZfVarIdx K) (ZfSinrIneqTermIdx K) where
  terms t :=
    let mL := zfSinrLhsMonomial K hK α hα k t
    let mR := zfSinrRhsMonomial K M hK hKM α hα pPTilde hpPTilde k
    { coeff := mL.coeff / mR.coeff
      coeff_pos := div_pos mL.coeff_pos mR.coeff_pos
      exp := mL.exp - mR.exp }

/-- Equivalence `(zfSinrIneqPosy ... k).eval (zfPack χ pP pD) ≤ 1 ↔ zfCondSinrBound ... k`. -/
theorem zfSinrIneqPosy_eval_le_one_iff {K M : ℕ} (hK : 0 < K) (hKM : K < M)
    {α pPTilde χ pP pD : Fin K → ℝ} (hα : ∀ i, 0 < α i) (hpPTilde : ∀ i, 0 < pPTilde i)
    (hχ : ∀ i, 0 < χ i) (hpP : ∀ i, 0 < pP i) (hpD : ∀ i, 0 < pD i) (k : Fin K) :
    (zfSinrIneqPosy K M hK hKM α hα pPTilde hpPTilde k).eval (zfPack χ pP pD) ≤ 1 ↔
      zfCondSinrBound K M α pP pD χ pPTilde k := by
  have hsum :
      (zfSinrIneqPosy K M hK hKM α hα pPTilde hpPTilde k).eval (zfPack χ pP pD) =
        (∑ t : ZfSinrIneqTermIdx K, (zfSinrLhsMonomial K hK α hα k t).eval (zfPack χ pP pD)) /
          (zfSinrRhsMonomial K M hK hKM α hα pPTilde hpPTilde k).eval (zfPack χ pP pD) := by
    rw [Optimization.Posynomial.eval_def, Finset.sum_div]
    exact Finset.sum_congr rfl fun t _ ↦ monomial_eval_div (zfSinrLhsMonomial K hK α hα k t)
      (zfSinrRhsMonomial K M hK hKM α hα pPTilde hpPTilde k)
      fun v ↦ by rcases v with m | (m | m) <;> simp [hχ, hpP, hpD]
  rw [hsum, zfSinrLhsMonomial_sum_eval hK hα hpP k,
    zfSinrRhsMonomial_eval hK hKM hα hpPTilde hpP k]
  have hrhs_pos : 0 < ((M : ℝ) - (K : ℝ)) * α k ^ 2 * (K : ℝ) * pP k * pD k *
      zfProdMonomial (zfPilotProdArg K α pPTilde) (zfPilotProdArg K α pP) := by
    have hMK : (0 : ℝ) < (M : ℝ) - (K : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hKM)
    have hprod := zfProdMonomial_pos (zfPilotProdArg_pos hK hα hpPTilde)
      (zfPilotProdArg_pos hK hα hpP)
    have := hα k; have := hpP k; have := hpD k; positivity
  rw [div_le_one hrhs_pos, zfCondSinrBound_iff]

end Papers.arxiv_1912_12438

end

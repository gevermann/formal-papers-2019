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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Interval.Set.UnorderedInterval

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Order.IntermediateValue

/-!
# Separable Polynomial Quadrature and Bernoulli Solutions (`arXiv:1904.00496v1`)

Case A.1 of Appendix A of `arXiv:1904.00496v1`: Lagrange partial-fraction decomposition, implicit
separable polynomial quadrature (real and complex), explicit real and complex $L = 1$ Bernoulli
solutions, and counterexamples to the two printed Case A.1 discrepancies, proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_1904_00496.lagrangeResidue`, `Papers.arxiv_1904_00496.lagrangeResidueR`,
  `Papers.arxiv_1904_00496.caseA1_partial_fraction`,
  `Papers.arxiv_1904_00496.caseA1_partial_fraction_real`.
- `Papers.arxiv_1904_00496.caseA1_implicit_integral`,
  `Papers.arxiv_1904_00496.caseA1_implicit_integral_complex`,
  `Papers.arxiv_1904_00496.caseA1_implicit_integral_cpow`,
  `Papers.arxiv_1904_00496.caseA1_printed_implicit_counterexample`.
- `Papers.arxiv_1904_00496.bernoulliSol`, `Papers.arxiv_1904_00496.hasDerivAt_bernoulliSol`,
  `Papers.arxiv_1904_00496.bernoulliSolC`, `Papers.arxiv_1904_00496.hasDerivAt_bernoulliSolC`,
  `Papers.arxiv_1904_00496.bernoulliSolC_pow_eq`,
  `Papers.arxiv_1904_00496.bernoulliPowSol`,
  `Papers.arxiv_1904_00496.hasDerivAt_bernoulliPowSol`,
  `Papers.arxiv_1904_00496.hasDerivAt_of_pow_eq_bernoulliPowSol`,
  `Papers.arxiv_1904_00496.caseA1_printed_bernoulli_counterexample`.

## Source correspondence

Anchored to `main.tex` (`arXiv:1904.00496v1`, Appendix A, Case A.1, Eq. (82) (`A1SolvSyst`,
`main.tex:2152`) and Eqs. (83)–(86b), lines 2150–2203).

## Formalization Notes

- Case A.1 implicit integral, Eq. (85) (`main.tex:2182`, `arXiv:1904.00496v1`): right-hand side is
  `exp(αL * t)` rather than `exp(t / αL)` (`caseA1_implicit_integral`,
  `caseA1_implicit_integral_complex`, `caseA1_implicit_integral_cpow`,
  `caseA1_printed_implicit_counterexample`).
- Case A.1 $L = 1$ Bernoulli formula, Eqs. (86a)–(86b) (`main.tex:2194–2201`, `arXiv:1904.00496v1`):
  bracket exponent is `-1 / M` rather than `-1` (`hasDerivAt_bernoulliSol`,
  `hasDerivAt_bernoulliSolC`, `caseA1_printed_bernoulli_counterexample`).
-/

public section

noncomputable section

namespace Papers.arxiv_1904_00496

private lemma eq_of_hasDerivAt_zero_on_uIcc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b : ℝ} (hf : ∀ s ∈ Set.uIcc a b, HasDerivAt f 0 s) : f b = f a := by
  have hnorm : ‖f b - f a‖ ≤ 0 * ‖b - a‖ :=
    Convex.norm_image_sub_le_of_norm_deriv_le
      (fun s hs ↦ (hf s hs).differentiableAt)
      (fun s hs ↦ by simp [(hf s hs).deriv])
      (convex_uIcc a b) Set.left_mem_uIcc Set.right_mem_uIcc
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm
  exact hnorm

private lemma partial_fraction_field {𝔽 : Type*} [Field 𝔽] {K : ℕ} (hK : 1 ≤ K)
    {r : Fin K → 𝔽} (hr : Function.Injective r) {y : 𝔽} (hy : ∀ n, y ≠ r n) :
    (∏ n : Fin K, (y - r n)⁻¹) =
      ∑ n : Fin K, (∏ j ∈ Finset.univ.erase n, (r n - r j))⁻¹ * (y - r n)⁻¹ := by
  have hne_univ : (Finset.univ : Finset (Fin K)).Nonempty :=
    ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  have hsum : ∑ n : Fin K, (Lagrange.basis Finset.univ r n).eval y = 1 := by
    have h := congrArg (Polynomial.eval y) (Lagrange.sum_basis hr.injOn hne_univ)
    simpa [Polynomial.eval_finsetSum] using h
  rw [Finset.prod_inv_distrib]
  have hmul : (∏ n : Fin K, (y - r n)) *
      (∑ n : Fin K, (∏ j ∈ Finset.univ.erase n, (r n - r j))⁻¹ * (y - r n)⁻¹) = 1 := by
    rw [Finset.mul_sum, ← hsum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hsplit : (∏ k : Fin K, (y - r k)) = (y - r n) * ∏ j ∈ Finset.univ.erase n, (y - r j) :=
      (Finset.mul_prod_erase Finset.univ (fun k ↦ y - r k) (Finset.mem_univ n)).symm
    have hbasis : (Lagrange.basis Finset.univ r n).eval y =
        (∏ j ∈ Finset.univ.erase n, (r n - r j))⁻¹ * ∏ j ∈ Finset.univ.erase n, (y - r j) := by
      simp only [Lagrange.basis, Lagrange.basisDivisor, Polynomial.eval_prod, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X, Finset.prod_mul_distrib,
        Finset.prod_inv_distrib]
    rw [hbasis, hsplit]
    have hyn : y - r n ≠ 0 := sub_ne_zero.mpr (hy n)
    field_simp [hyn]
  exact inv_eq_of_mul_eq_one_right hmul

/-! ### Case A.1: Separable polynomial ODEs and Bernoulli specialization -/

/-- The `n`-th Lagrange partial fraction residue `(∏_{j ≠ n} (r n - r j))⁻¹` over `ℂ`. -/
def lagrangeResidue {K : ℕ} (r : Fin K → ℂ) (n : Fin K) : ℂ :=
  (∏ j ∈ Finset.univ.erase n, (r n - r j))⁻¹

theorem lagrangeResidue_def {K : ℕ} (r : Fin K → ℂ) (n : Fin K) :
    lagrangeResidue r n = (∏ j ∈ Finset.univ.erase n, (r n - r j))⁻¹ := by
  rfl

/-- The `n`-th Lagrange partial fraction residue `(∏_{j ≠ n} (r n - r j))⁻¹` over `ℝ`. -/
def lagrangeResidueR {K : ℕ} (r : Fin K → ℝ) (n : Fin K) : ℝ :=
  (∏ j ∈ Finset.univ.erase n, (r n - r j))⁻¹

theorem lagrangeResidueR_def {K : ℕ} (r : Fin K → ℝ) (n : Fin K) :
    lagrangeResidueR r n = (∏ j ∈ Finset.univ.erase n, (r n - r j))⁻¹ := by
  rfl

/-- Partial fraction decomposition for a product of `K ≥ 1` distinct simple complex linear
factors. -/
theorem caseA1_partial_fraction {K : ℕ} (hK : 1 ≤ K) {r : Fin K → ℂ}
    (hr : Function.Injective r) {y : ℂ} (hy : ∀ n, y ≠ r n) :
    (∏ n : Fin K, (y - r n)⁻¹) = ∑ n : Fin K, lagrangeResidue r n * (y - r n)⁻¹ :=
  partial_fraction_field hK hr hy

/-- Partial fraction decomposition for a product of `K ≥ 1` distinct simple real linear
factors. -/
theorem caseA1_partial_fraction_real {K : ℕ} (hK : 1 ≤ K) {r : Fin K → ℝ}
    (hr : Function.Injective r) {y : ℝ} (hy : ∀ n, y ≠ r n) :
    (∏ n : Fin K, (y - r n)⁻¹) = ∑ n : Fin K, lagrangeResidueR r n * (y - r n)⁻¹ :=
  partial_fraction_field hK hr hy

/-- Repaired implicit integral identity for Case A.1: if `y` solves
`y'(s) = αL * ∏ n, (y s - r n)` on `uIcc 0 T` with `K ≥ 1` distinct roots `r n` avoided along
the trajectory, then `∏ n, ((y T - r n) / (y 0 - r n)) ^ lagrangeResidueR r n = exp (αL * T)`. -/
theorem caseA1_implicit_integral {K : ℕ} (hK : 1 ≤ K) {αL T : ℝ} {r : Fin K → ℝ}
    (hr : Function.Injective r) {y : ℝ → ℝ}
    (hode : ∀ s ∈ Set.uIcc 0 T, HasDerivAt y (αL * ∏ n : Fin K, (y s - r n)) s)
    (hne : ∀ s ∈ Set.uIcc 0 T, ∀ n, y s ≠ r n) :
    (∏ n : Fin K, ((y T - r n) / (y 0 - r n)) ^ lagrangeResidueR r n) = Real.exp (αL * T) := by
  have hy_cont : ContinuousOn y (Set.uIcc 0 T) :=
    fun s hs ↦ (hode s hs).continuousAt.continuousWithinAt
  have hpos : ∀ s ∈ Set.uIcc 0 T, ∀ n, 0 < (y s - r n) / (y 0 - r n) := by
    intro s hs n
    by_contra hle
    push Not at hle
    have hsub : Set.uIcc 0 s ⊆ Set.uIcc 0 T := Set.uIcc_subset_uIcc Set.left_mem_uIcc hs
    let g : ℝ → ℝ := fun u ↦ (y u - r n) / (y 0 - r n)
    have hg_cont : ContinuousOn g (Set.uIcc 0 s) :=
      ((hy_cont.mono hsub).sub continuousOn_const).div_const _
    have hg0 : g 0 = 1 := div_self (sub_ne_zero.mpr (hne 0 Set.left_mem_uIcc n))
    have hzero_mem : (0 : ℝ) ∈ Set.Icc (g s) (g 0) := ⟨hle, by linarith⟩
    have hmem_uIcc : (0 : ℝ) ∈ Set.uIcc (g 0) (g s) := by
      rw [Set.uIcc_comm]
      exact Set.Icc_subset_uIcc hzero_mem
    obtain ⟨c, hc, hgc⟩ := intermediate_value_uIcc hg_cont hmem_uIcc
    have h0ne : y 0 - r n ≠ 0 := sub_ne_zero.mpr (hne 0 Set.left_mem_uIcc n)
    have hcn : y c - r n = 0 := (div_eq_zero_iff.mp hgc).resolve_right h0ne
    exact hne c (hsub hc) n (sub_eq_zero.mp hcn)
  let H : ℝ → ℝ := fun s ↦
    (∑ n : Fin K, lagrangeResidueR r n * Real.log ((y s - r n) / (y 0 - r n))) - αL * s
  have hH_deriv : ∀ s ∈ Set.uIcc 0 T, HasDerivAt H 0 s := by
    intro s hs
    have hterm : ∀ n : Fin K,
        HasDerivAt (fun u ↦ lagrangeResidueR r n * Real.log ((y u - r n) / (y 0 - r n)))
          (lagrangeResidueR r n * (y s - r n)⁻¹ * (αL * ∏ k : Fin K, (y s - r k))) s := by
      intro n
      have h0ne : y 0 - r n ≠ 0 := sub_ne_zero.mpr (hne 0 Set.left_mem_uIcc n)
      have hsne : y s - r n ≠ 0 := sub_ne_zero.mpr (hne s hs n)
      have hq : HasDerivAt (fun u ↦ (y u - r n) / (y 0 - r n))
          ((αL * ∏ k : Fin K, (y s - r k)) / (y 0 - r n)) s :=
        ((hode s hs).sub_const (r n)).div_const (y 0 - r n)
      have hlog := (hq.log (hpos s hs n).ne').const_mul (lagrangeResidueR r n)
      convert hlog using 1
      field_simp [h0ne, hsne]
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun n _ ↦ hterm n
    have hlin : HasDerivAt (fun u ↦ αL * u) αL s := by
      simpa using (hasDerivAt_id s).const_mul αL
    have hsub := hsum.sub hlin
    convert hsub using 1
    rw [← Finset.sum_mul, ← caseA1_partial_fraction_real hK hr (hne s hs)]
    have hprod_ne : (∏ k : Fin K, (y s - r k)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ sub_ne_zero.mpr (hne s hs k)
    have hpinv : (∏ n : Fin K, (y s - r n)⁻¹) = (∏ n : Fin K, (y s - r n))⁻¹ := by
      rw [Finset.prod_inv_distrib]
    rw [hpinv]
    field_simp [hprod_ne]
    ring
  have hHT : H T = H 0 := eq_of_hasDerivAt_zero_on_uIcc hH_deriv
  have hH0 : H 0 = 0 := by
    simp only [H, mul_zero, sub_zero]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    rw [div_self (sub_ne_zero.mpr (hne 0 Set.left_mem_uIcc n)), Real.log_one, mul_zero]
  have hlog_eq :
      ∑ n : Fin K, lagrangeResidueR r n * Real.log ((y T - r n) / (y 0 - r n)) = αL * T := by
    have : H T = 0 := hHT.trans hH0
    dsimp only [H] at this
    linarith
  rw [← hlog_eq, Real.exp_sum]
  refine Finset.prod_congr rfl fun n _ ↦ ?_
  rw [Real.rpow_def_of_pos (hpos T Set.right_mem_uIcc n), mul_comm]

/-- Counterexample with `K = 2` distinct linear factors (`r = ![0, 1]`, `αL = -2`, `T = 1`,
`y(t) = 2 / (2 - exp (-2 * t))`) refuting the printed Case A.1 implicit integral right-hand
side `exp(T / αL)`: `y` solves the ODE on `uIcc 0 1` avoiding both roots, yet the product equals
`exp (-2) ≠ exp (-1 / 2)`. -/
theorem caseA1_printed_implicit_counterexample :
    ∃ (K : ℕ) (αL T : ℝ) (r : Fin K → ℝ) (y : ℝ → ℝ),
      2 ≤ K ∧ Function.Injective r ∧ αL ≠ 0 ∧ 0 < T ∧
      (∀ s ∈ Set.uIcc 0 T, HasDerivAt y (αL * ∏ n : Fin K, (y s - r n)) s) ∧
      (∀ s ∈ Set.uIcc 0 T, ∀ n, y s ≠ r n) ∧
      (∏ n : Fin K, ((y T - r n) / (y 0 - r n)) ^ lagrangeResidueR r n) ≠ Real.exp (T / αL) := by
  let r : Fin 2 → ℝ := ![0, 1]
  let y : ℝ → ℝ := fun s ↦ 2 / (2 - Real.exp (-2 * s))
  have hr : Function.Injective r := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [r] at hij ⊢
  have hden_pos : ∀ s ∈ Set.uIcc (0 : ℝ) 1, 0 < 2 - Real.exp (-2 * s) := by
    intro s hs
    rw [Set.uIcc_of_le zero_le_one] at hs
    have hexp_le : Real.exp (-2 * s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hs.1])
    linarith
  have hode : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt y ((-2 : ℝ) * ∏ n : Fin 2, (y s - r n)) s := by
    intro s hs
    have hd_ne : 2 - Real.exp (-2 * s) ≠ 0 := (hden_pos s hs).ne'
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-2 * u)) (-2 * Real.exp (-2 * s)) s := by
      convert ((hasDerivAt_id s).const_mul (-2 : ℝ)).exp using 1
      · ext u; simp only [id_eq]
      · simp only [id_eq]; ring
    have hsub : HasDerivAt (fun u : ℝ ↦ 2 - Real.exp (-2 * u)) (2 * Real.exp (-2 * s)) s := by
      convert hexp.const_sub 2 using 1; ring
    convert (hasDerivAt_const s (2 : ℝ)).div hsub hd_ne using 1
    dsimp only [y, r]
    rw [Fin.prod_univ_two]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    set E := Real.exp (-2 * s)
    have hdE : 2 - E ≠ 0 := hd_ne
    field_simp [hdE]
    ring
  have hne : ∀ s ∈ Set.uIcc (0 : ℝ) 1, ∀ n : Fin 2, y s ≠ r n := by
    intro s hs n
    have hd_pos := hden_pos s hs
    have hd_lt : 2 - Real.exp (-2 * s) < 2 := by
      have hexp_pos : 0 < Real.exp (-2 * s) := Real.exp_pos _
      linarith
    fin_cases n
    · dsimp only [y, r]
      exact div_ne_zero two_ne_zero hd_pos.ne'
    · dsimp only [y, r]
      intro h1
      have : 2 = 2 - Real.exp (-2 * s) := (div_eq_one_iff_eq hd_pos.ne').mp h1
      linarith
  refine ⟨2, -2, 1, r, y, le_rfl, hr, by norm_num, zero_lt_one, hode, hne, ?_⟩
  rw [caseA1_implicit_integral (by decide : 1 ≤ 2) hr hode hne]
  intro hEq
  have := Real.exp_injective hEq
  norm_num at this

/-- Global complex implicit integral identity for Case A.1: if `y : ℝ → ℂ` solves
`y'(s) = αL * ∏ n, (y s - r n)` on `uIcc 0 T` with `K ≥ 1` distinct complex roots `r n` avoided
along the trajectory, then there exist continuous differentiable logarithmic branches `L n` with
`L n 0 = 0`, `exp (L n s) = (y s - r n) / (y 0 - r n)`, and
`∏ n, exp (lagrangeResidue r n * L n T) = exp (αL * T)`. -/
theorem caseA1_implicit_integral_complex {K : ℕ} (hK : 1 ≤ K) {αL : ℂ} {T : ℝ} {r : Fin K → ℂ}
    (hr : Function.Injective r) {y : ℝ → ℂ}
    (hode : ∀ s ∈ Set.uIcc 0 T, HasDerivAt y (αL * ∏ n : Fin K, (y s - r n)) s)
    (hne : ∀ s ∈ Set.uIcc 0 T, ∀ n, y s ≠ r n) :
    ∃ L : Fin K → ℝ → ℂ,
      (∀ n, L n 0 = 0) ∧
      (∀ n, ∀ s ∈ Set.uIcc 0 T, Complex.exp (L n s) = (y s - r n) / (y 0 - r n)) ∧
      (∏ n : Fin K, Complex.exp (lagrangeResidue r n * L n T)) = Complex.exp (αL * (T : ℂ)) := by
  have hle : min (0 : ℝ) T ≤ max (0 : ℝ) T := min_le_max
  have hy_cont : ContinuousOn y (Set.Icc (min 0 T) (max 0 T)) :=
    fun u hu ↦ (hode u hu).continuousAt.continuousWithinAt
  let yExt : ℝ → ℂ := fun s ↦ y (Set.projIcc (min 0 T) (max 0 T) hle s)
  have hyExt_cont : Continuous yExt :=
    hy_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun x ↦ (Set.projIcc (min 0 T) (max 0 T) hle x).2
  have hyExt_eq : ∀ s ∈ Set.uIcc 0 T, yExt s = y s := fun s hs ↦ by
    dsimp only [yExt]
    congr 1
    exact congrArg Subtype.val (Set.projIcc_of_mem hle hs)
  have hyExt_ne : ∀ s n, yExt s ≠ r n := fun s n ↦
    hne (Set.projIcc (min 0 T) (max 0 T) hle s) (Set.projIcc (min 0 T) (max 0 T) hle s).2 n
  let f : Fin K → ℝ → ℂ := fun n u ↦
    (αL * ∏ k : Fin K, (yExt u - r k)) / (yExt u - r n)
  let L : Fin K → ℝ → ℂ := fun n s ↦ ∫ u in (0 : ℝ)..s, f n u
  have hf_cont : ∀ n, Continuous (f n) := fun n ↦ by
    refine Continuous.div ?_ (hyExt_cont.sub continuous_const)
      fun u ↦ sub_ne_zero.mpr (hyExt_ne u n)
    fun_prop
  have hL_deriv : ∀ n, ∀ s ∈ Set.uIcc 0 T,
      HasDerivAt (L n) ((αL * ∏ k : Fin K, (y s - r k)) / (y s - r n)) s := by
    intro n s hs
    have h := intervalIntegral.integral_hasDerivAt_right
      ((hf_cont n).intervalIntegrable 0 s)
      (hf_cont n).stronglyMeasurable.stronglyMeasurableAtFilter
      (hf_cont n).continuousAt
    convert h using 1
    dsimp only [f]
    rw [hyExt_eq s hs]
  refine ⟨L, fun n ↦ by simp [L], ?_, ?_⟩
  · intro n s hs
    have hsub : Set.uIcc 0 s ⊆ Set.uIcc 0 T := Set.uIcc_subset_uIcc Set.left_mem_uIcc hs
    let g : ℝ → ℂ := fun u ↦ (y u - r n) * Complex.exp (-L n u)
    have hg_deriv : ∀ u ∈ Set.uIcc 0 s, HasDerivAt g 0 u := by
      intro u hu
      have huT : u ∈ Set.uIcc 0 T := hsub hu
      have hyu := (hode u huT).sub_const (r n)
      have hLu := (hL_deriv n u huT).neg.cexp
      convert hyu.mul hLu using 1
      have hyn : y u - r n ≠ 0 := sub_ne_zero.mpr (hne u huT n)
      field_simp [hyn]
      ring
    have hgs : g s = g 0 := eq_of_hasDerivAt_zero_on_uIcc hg_deriv
    have hg0 : g 0 = y 0 - r n := by simp [g, L]
    rw [hg0] at hgs
    have h1 : y s - r n = (y 0 - r n) * Complex.exp (L n s) := by
      calc y s - r n
          = g s * Complex.exp (L n s) := by
            dsimp only [g]
            rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
        _ = (y 0 - r n) * Complex.exp (L n s) := by rw [hgs]
    have h0ne : y 0 - r n ≠ 0 := sub_ne_zero.mpr (hne 0 Set.left_mem_uIcc n)
    exact (eq_div_iff h0ne).mpr (by rw [mul_comm, ← h1])
  · let G : ℝ → ℂ := fun s ↦ (∑ n : Fin K, lagrangeResidue r n * L n s) - αL * (s : ℂ)
    have hG_deriv : ∀ s ∈ Set.uIcc 0 T, HasDerivAt G 0 s := by
      intro s hs
      have hterm : ∀ n : Fin K,
          HasDerivAt (fun u ↦ lagrangeResidue r n * L n u)
            (lagrangeResidue r n * ((αL * ∏ k : Fin K, (y s - r k)) / (y s - r n))) s :=
        fun n ↦ (hL_deriv n s hs).const_mul (lagrangeResidue r n)
      have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun n _ ↦ hterm n
      have hlin : HasDerivAt (fun u : ℝ ↦ αL * (u : ℂ)) αL s := by
        have h := Complex.ofRealCLM.hasDerivAt (x := s)
        simpa [mul_one] using h.const_mul αL
      convert hsum.sub hlin using 1
      have hpf := caseA1_partial_fraction hK hr (hne s hs)
      have hprod_ne : (∏ k : Fin K, (y s - r k)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun k _ ↦ sub_ne_zero.mpr (hne s hs k)
      have hpinv : (∏ n : Fin K, (y s - r n)⁻¹) = (∏ n : Fin K, (y s - r n))⁻¹ := by
        rw [Finset.prod_inv_distrib]
      have hsum_eq :
          (∑ n : Fin K, lagrangeResidue r n * ((αL * ∏ k : Fin K, (y s - r k)) / (y s - r n))) =
            αL := by
        calc ∑ n : Fin K, lagrangeResidue r n * ((αL * ∏ k : Fin K, (y s - r k)) / (y s - r n))
            = (∑ n : Fin K, lagrangeResidue r n * (y s - r n)⁻¹) *
                (αL * ∏ k : Fin K, (y s - r k)) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun n _ ↦ ?_
              ring
          _ = (∏ n : Fin K, (y s - r n))⁻¹ * (αL * ∏ k : Fin K, (y s - r k)) := by
              rw [← hpf, hpinv]
          _ = αL := by field_simp [hprod_ne]
      rw [hsum_eq, sub_self]
    have hGT : G T = G 0 := eq_of_hasDerivAt_zero_on_uIcc hG_deriv
    have hG0 : G 0 = 0 := by simp [G, L]
    have hsumT : ∑ n : Fin K, lagrangeResidue r n * L n T = αL * (T : ℂ) :=
      sub_eq_zero.mp (hGT.trans hG0)
    rw [← Complex.exp_sum, hsumT]

/-- Repaired complex principal-branch implicit integral identity for Case A.1: if `y : ℝ → ℂ`
solves `y'(s) = αL * ∏ n, (y s - r n)` on `uIcc 0 T` with `K ≥ 1` distinct complex roots `r n`
and `(y s - r n) / (y 0 - r n) ∈ Complex.slitPlane` along `uIcc 0 T`, then
`∏ n, ((y T - r n) / (y 0 - r n)) ^ lagrangeResidue r n = exp (αL * T)`. -/
theorem caseA1_implicit_integral_cpow {K : ℕ} (hK : 1 ≤ K) {αL : ℂ} {T : ℝ} {r : Fin K → ℂ}
    (hr : Function.Injective r) {y : ℝ → ℂ}
    (hode : ∀ s ∈ Set.uIcc 0 T, HasDerivAt y (αL * ∏ n : Fin K, (y s - r n)) s)
    (hslit : ∀ s ∈ Set.uIcc 0 T, ∀ n, (y s - r n) / (y 0 - r n) ∈ Complex.slitPlane) :
    (∏ n : Fin K, ((y T - r n) / (y 0 - r n)) ^ lagrangeResidue r n) =
      Complex.exp (αL * (T : ℂ)) := by
  have hne : ∀ s ∈ Set.uIcc 0 T, ∀ n, y s ≠ r n := by
    intro s hs n hEq
    have h0 : (y s - r n) / (y 0 - r n) = 0 := by simp [hEq]
    have hsl := hslit s hs n
    rw [h0] at hsl
    exact Complex.zero_notMem_slitPlane hsl
  let H : ℝ → ℂ := fun s ↦
    (∑ n : Fin K, lagrangeResidue r n * Complex.log ((y s - r n) / (y 0 - r n))) - αL * (s : ℂ)
  have hH_deriv : ∀ s ∈ Set.uIcc 0 T, HasDerivAt H 0 s := by
    intro s hs
    have hterm : ∀ n : Fin K,
        HasDerivAt (fun u ↦ lagrangeResidue r n * Complex.log ((y u - r n) / (y 0 - r n)))
          (lagrangeResidue r n * (y s - r n)⁻¹ * (αL * ∏ k : Fin K, (y s - r k))) s := by
      intro n
      have h0ne : y 0 - r n ≠ 0 := sub_ne_zero.mpr (hne 0 Set.left_mem_uIcc n)
      have hsne : y s - r n ≠ 0 := sub_ne_zero.mpr (hne s hs n)
      have hq : HasDerivAt (fun u ↦ (y u - r n) / (y 0 - r n))
          ((αL * ∏ k : Fin K, (y s - r k)) / (y 0 - r n)) s :=
        ((hode s hs).sub_const (r n)).div_const (y 0 - r n)
      have hlog := ((Complex.hasDerivAt_log (hslit s hs n)).comp s hq).const_mul
        (lagrangeResidue r n)
      convert hlog using 1
      · rfl
      · field_simp [h0ne, hsne]
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun n _ ↦ hterm n
    have hlin : HasDerivAt (fun u : ℝ ↦ αL * (u : ℂ)) αL s := by
      have h := Complex.ofRealCLM.hasDerivAt (x := s)
      simpa [mul_one] using h.const_mul αL
    have hsub := hsum.sub hlin
    convert hsub using 1
    rw [← Finset.sum_mul, ← caseA1_partial_fraction hK hr (hne s hs)]
    have hprod_ne : (∏ k : Fin K, (y s - r k)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ sub_ne_zero.mpr (hne s hs k)
    have hpinv : (∏ n : Fin K, (y s - r n)⁻¹) = (∏ n : Fin K, (y s - r n))⁻¹ := by
      rw [Finset.prod_inv_distrib]
    rw [hpinv]
    field_simp [hprod_ne]
    ring
  have hHT : H T = H 0 := eq_of_hasDerivAt_zero_on_uIcc hH_deriv
  have hH0 : H 0 = 0 := by
    simp only [H, Complex.ofReal_zero, mul_zero, sub_zero]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    rw [div_self (sub_ne_zero.mpr (hne 0 Set.left_mem_uIcc n)), Complex.log_one, mul_zero]
  have hlog_eq :
      ∑ n : Fin K, lagrangeResidue r n * Complex.log ((y T - r n) / (y 0 - r n)) =
        αL * (T : ℂ) := by
    have : H T = 0 := hHT.trans hH0
    dsimp only [H] at this
    exact sub_eq_zero.mp this
  rw [← hlog_eq, Complex.exp_sum]
  refine Finset.prod_congr rfl fun n _ ↦ ?_
  have hq_ne : (y T - r n) / (y 0 - r n) ≠ 0 :=
    Complex.slitPlane_ne_zero (hslit T Set.right_mem_uIcc n)
  rw [Complex.cpow_def_of_ne_zero hq_ne, mul_comm]

/-- Explicit real solution of the Case A.1 (`L = 1`) Bernoulli ODE
`y' = A * y + B * y ^ (M + 1)` with initial datum `y(0) = y₀`. -/
def bernoulliSol (A B : ℝ) (M : ℕ) (y₀ t : ℝ) : ℝ :=
  y₀ * Real.exp (A * t) *
    (1 + (B / A) * y₀ ^ M * (1 - Real.exp (M * A * t))) ^ (-(1 : ℝ) / M)

theorem bernoulliSol_def (A B : ℝ) (M : ℕ) (y₀ t : ℝ) :
    bernoulliSol A B M y₀ t =
      y₀ * Real.exp (A * t) *
        (1 + (B / A) * y₀ ^ M * (1 - Real.exp (M * A * t))) ^ (-(1 : ℝ) / M) := by
  rfl

@[simp]
theorem bernoulliSol_zero (A B : ℝ) (M : ℕ) (y₀ : ℝ) :
    bernoulliSol A B M y₀ 0 = y₀ := by
  simp [bernoulliSol]

/-- Repaired Case A.1 (`L = 1`) Bernoulli theorem: for `A ≠ 0`, `M ≠ 0`, and positive bracket
`1 + (B / A) * y₀ ^ M * (1 - exp (M * A * t))`, `bernoulliSol A B M y₀` solves
`y' = A * y + B * y ^ (M + 1)`. -/
theorem hasDerivAt_bernoulliSol {A B y₀ t : ℝ} {M : ℕ} (hA : A ≠ 0) (hM : M ≠ 0)
    (hpos : 0 < 1 + (B / A) * y₀ ^ M * (1 - Real.exp (M * A * t))) :
    HasDerivAt (bernoulliSol A B M y₀)
      (A * bernoulliSol A B M y₀ t + B * bernoulliSol A B M y₀ t ^ (M + 1)) t := by
  have hMR : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  have hf : HasDerivAt (fun s ↦ y₀ * Real.exp (A * s)) (A * (y₀ * Real.exp (A * t))) t := by
    have h := (((hasDerivAt_id t).const_mul A).exp).const_mul y₀
    simpa [mul_comm, mul_left_comm, mul_assoc] using h
  have hu : HasDerivAt (fun s ↦ 1 + (B / A) * y₀ ^ M * (1 - Real.exp (M * A * s)))
      (-(M : ℝ) * B * y₀ ^ M * Real.exp (M * A * t)) t := by
    have h1 := ((hasDerivAt_id t).const_mul ((M : ℝ) * A)).exp
    have h2 := ((h1.const_sub 1).const_mul ((B / A) * y₀ ^ M)).const_add 1
    convert h2 using 1
    · ext s; simp only [id_eq]
    · simp only [id_eq]
      field_simp [hA]
  have hpow := hu.rpow_const (p := -(1 : ℝ) / M) (Or.inl hpos.ne')
  have hmul := hf.mul hpow
  convert hmul using 1
  · ext s
    rfl
  · set u := 1 + (B / A) * y₀ ^ M * (1 - Real.exp (M * A * t)) with hu_def
    have hupow : (u ^ (-(1 : ℝ) / M)) ^ (M + 1) = u ^ (-(1 : ℝ) / M - 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
      congr 1
      push_cast
      field_simp [hMR]
      ring
    have hexp : Real.exp (A * t) ^ (M + 1) = Real.exp (A * t) * Real.exp (M * A * t) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [bernoulliSol_def, ← hu_def, mul_pow, mul_pow, hupow, hexp]
    field_simp [hMR]
    ring

private lemma hasDerivAt_cpow_const_ofReal {u : ℝ → ℂ} {u' : ℂ} {t : ℝ} {c : ℂ}
    (hu : HasDerivAt u u' t) (hslit : u t ∈ Complex.slitPlane) :
    HasDerivAt (fun s ↦ u s ^ c) (c * u t ^ (c - 1) * u') t := by
  have hlog := (Complex.hasDerivAt_log hslit).comp t hu
  have hexp := (hlog.const_mul c).cexp
  have hmem : ∀ᶠ s in nhds t, u s ∈ Complex.slitPlane :=
    hu.continuousAt.preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds hslit)
  have hev : (fun s ↦ Complex.exp (c * (Complex.log ∘ u) s)) =ᶠ[nhds t] (fun s ↦ u s ^ c) := by
    filter_upwards [hmem] with s hs
    rw [Function.comp_apply, Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hs), mul_comm]
  have hd := hexp.congr_of_eventuallyEq hev.symm
  convert hd using 1
  have hut_ne : u t ≠ 0 := Complex.slitPlane_ne_zero hslit
  rw [Function.comp_apply, Complex.cpow_def_of_ne_zero hut_ne]
  have heq : Complex.exp (Complex.log (u t) * (c - 1)) * u t =
      Complex.exp (c * Complex.log (u t)) := by
    conv_lhs =>
      rhs
      rw [← Complex.exp_log hut_ne]
    rw [← Complex.exp_add]
    congr 1
    ring
  calc c * Complex.exp (Complex.log (u t) * (c - 1)) * u'
      = c * (Complex.exp (Complex.log (u t) * (c - 1)) * u t) * (u' / u t) := by
        field_simp [hut_ne]
    _ = Complex.exp (c * Complex.log (u t)) * (c * ((u t)⁻¹ * u')) := by
        rw [heq]; ring

/-- Explicit complex principal-branch solution of the Case A.1 (`L = 1`) Bernoulli ODE
`y' = A * y + B * y ^ (M + 1)` with initial datum `y(0) = y₀`. -/
def bernoulliSolC (A B : ℂ) (M : ℕ) (y₀ : ℂ) (t : ℝ) : ℂ :=
  y₀ * Complex.exp (A * (t : ℂ)) *
    (1 + (B / A) * y₀ ^ M * (1 - Complex.exp ((M : ℂ) * A * (t : ℂ)))) ^ (-(1 : ℂ) / M)

theorem bernoulliSolC_def (A B : ℂ) (M : ℕ) (y₀ : ℂ) (t : ℝ) :
    bernoulliSolC A B M y₀ t =
      y₀ * Complex.exp (A * (t : ℂ)) *
        (1 + (B / A) * y₀ ^ M * (1 - Complex.exp ((M : ℂ) * A * (t : ℂ)))) ^
          (-(1 : ℂ) / M) := by
  rfl

@[simp]
theorem bernoulliSolC_zero (A B : ℂ) (M : ℕ) (y₀ : ℂ) :
    bernoulliSolC A B M y₀ 0 = y₀ := by
  simp [bernoulliSolC]

/-- Repaired complex Case A.1 (`L = 1`) Bernoulli theorem: for `A ≠ 0`, `M ≠ 0`, and bracket
`1 + (B / A) * y₀ ^ M * (1 - exp (M * A * t)) ∈ Complex.slitPlane`, `bernoulliSolC A B M y₀`
solves `y' = A * y + B * y ^ (M + 1)`. -/
theorem hasDerivAt_bernoulliSolC {A B y₀ : ℂ} {M : ℕ} {t : ℝ} (hA : A ≠ 0) (hM : M ≠ 0)
    (hslit : 1 + (B / A) * y₀ ^ M * (1 - Complex.exp ((M : ℂ) * A * (t : ℂ))) ∈
      Complex.slitPlane) :
    HasDerivAt (bernoulliSolC A B M y₀)
      (A * bernoulliSolC A B M y₀ t + B * bernoulliSolC A B M y₀ t ^ (M + 1)) t := by
  have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  have hlin1 : HasDerivAt (fun s : ℝ ↦ A * (s : ℂ)) A t := by
    have h := Complex.ofRealCLM.hasDerivAt (x := t)
    simpa [mul_one] using h.const_mul A
  have hf : HasDerivAt (fun s : ℝ ↦ y₀ * Complex.exp (A * (s : ℂ)))
      (A * (y₀ * Complex.exp (A * (t : ℂ)))) t := by
    convert hlin1.cexp.const_mul y₀ using 1
    ring
  have hlinM : HasDerivAt (fun s : ℝ ↦ (M : ℂ) * A * (s : ℂ)) ((M : ℂ) * A) t := by
    have h := Complex.ofRealCLM.hasDerivAt (x := t)
    simpa [mul_one] using h.const_mul ((M : ℂ) * A)
  have hu : HasDerivAt
      (fun s : ℝ ↦ 1 + (B / A) * y₀ ^ M * (1 - Complex.exp ((M : ℂ) * A * (s : ℂ))))
      (-(M : ℂ) * B * y₀ ^ M * Complex.exp ((M : ℂ) * A * (t : ℂ))) t := by
    have h1 := ((hlinM.cexp.const_sub 1).const_mul ((B / A) * y₀ ^ M)).const_add 1
    convert h1 using 1
    field_simp [hA]
  have hpow := hasDerivAt_cpow_const_ofReal (c := -(1 : ℂ) / M) hu hslit
  have hmul := hf.mul hpow
  convert hmul using 1
  · ext s
    rfl
  · set u := 1 + (B / A) * y₀ ^ M * (1 - Complex.exp ((M : ℂ) * A * (t : ℂ))) with hu_def
    have hu_ne : u ≠ 0 := Complex.slitPlane_ne_zero hslit
    have hupow : (u ^ (-(1 : ℂ) / M)) ^ (M + 1) = u ^ (-(1 : ℂ) / M - 1) := by
      rw [Complex.cpow_def_of_ne_zero hu_ne, Complex.cpow_def_of_ne_zero hu_ne,
        ← Complex.exp_nat_mul]
      congr 1
      push_cast
      field_simp [hMC]
      ring
    have hexp : Complex.exp (A * (t : ℂ)) ^ (M + 1) =
        Complex.exp (A * (t : ℂ)) * Complex.exp ((M : ℂ) * A * (t : ℂ)) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [bernoulliSolC_def, ← hu_def, mul_pow, mul_pow, hupow, hexp]
    field_simp [hMC]
    ring

/-- Complex power-form solution `w(t) = y(t) ^ M` for the Bernoulli ODE
`y' = A * y + B * y ^ (M + 1)`. -/
def bernoulliPowSol (A B : ℂ) (M : ℕ) (y₀ : ℂ) (t : ℝ) : ℂ :=
  y₀ ^ M * Complex.exp (M * A * t) /
    (1 + (B / A) * y₀ ^ M * (1 - Complex.exp (M * A * t)))

theorem bernoulliPowSol_def (A B : ℂ) (M : ℕ) (y₀ : ℂ) (t : ℝ) :
    bernoulliPowSol A B M y₀ t =
      y₀ ^ M * Complex.exp (M * A * t) /
        (1 + (B / A) * y₀ ^ M * (1 - Complex.exp (M * A * t))) := by
  rfl

/-- The complex principal-branch Bernoulli solution satisfies
`bernoulliSolC A B M y₀ t ^ M = bernoulliPowSol A B M y₀ t` whenever `M ≠ 0` and the denominator
is nonzero. -/
theorem bernoulliSolC_pow_eq {A B y₀ : ℂ} {M : ℕ} {t : ℝ} (hM : M ≠ 0)
    (hden : 1 + (B / A) * y₀ ^ M * (1 - Complex.exp ((M : ℂ) * A * (t : ℂ))) ≠ 0) :
    bernoulliSolC A B M y₀ t ^ M = bernoulliPowSol A B M y₀ t := by
  have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  set u := 1 + (B / A) * y₀ ^ M * (1 - Complex.exp ((M : ℂ) * A * (t : ℂ))) with hu_def
  have hupow : (u ^ (-(1 : ℂ) / M)) ^ M = u⁻¹ := by
    rw [Complex.cpow_def_of_ne_zero hden, ← Complex.exp_nat_mul]
    have hexp_eq : (M : ℂ) * (Complex.log u * (-(1 : ℂ) / M)) = -Complex.log u := by
      field_simp [hMC]
    rw [hexp_eq, Complex.exp_neg, Complex.exp_log hden]
  have hexpM : Complex.exp (A * (t : ℂ)) ^ M = Complex.exp ((M : ℂ) * A * (t : ℂ)) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  rw [bernoulliSolC_def, bernoulliPowSol_def, ← hu_def, mul_pow, mul_pow, hupow, hexpM,
    div_eq_mul_inv]

@[simp]
theorem bernoulliPowSol_zero (A B : ℂ) (M : ℕ) (y₀ : ℂ) :
    bernoulliPowSol A B M y₀ 0 = y₀ ^ M := by
  simp [bernoulliPowSol]

/-- The complex power-form function `w = bernoulliPowSol A B M y₀` satisfies the Riccati ODE
`w' = M * A * w + M * B * w ^ 2` wherever its denominator is nonzero. -/
theorem hasDerivAt_bernoulliPowSol {A B y₀ : ℂ} {M : ℕ} {t : ℝ} (hA : A ≠ 0)
    (hden : 1 + (B / A) * y₀ ^ M * (1 - Complex.exp (M * A * t)) ≠ 0) :
    HasDerivAt (bernoulliPowSol A B M y₀)
      (M * A * bernoulliPowSol A B M y₀ t + M * B * bernoulliPowSol A B M y₀ t ^ 2) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ (M : ℂ) * A * (s : ℂ)) ((M : ℂ) * A) t := by
    have h := Complex.ofRealCLM.hasDerivAt (x := t)
    simpa [mul_one] using h.const_mul ((M : ℂ) * A)
  have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp ((M : ℂ) * A * (s : ℂ)))
      (Complex.exp ((M : ℂ) * A * (t : ℂ)) * ((M : ℂ) * A)) t := hlin.cexp
  have hnum : HasDerivAt (fun s : ℝ ↦ y₀ ^ M * Complex.exp ((M : ℂ) * A * (s : ℂ)))
      ((M : ℂ) * A * (y₀ ^ M * Complex.exp ((M : ℂ) * A * (t : ℂ)))) t := by
    convert hexp.const_mul (y₀ ^ M) using 1
    ring
  have hdenom : HasDerivAt
      (fun s : ℝ ↦ 1 + (B / A) * y₀ ^ M * (1 - Complex.exp ((M : ℂ) * A * (s : ℂ))))
      (-((M : ℂ) * B * (y₀ ^ M * Complex.exp ((M : ℂ) * A * (t : ℂ))))) t := by
    have h := ((hexp.const_sub 1).const_mul ((B / A) * y₀ ^ M)).const_add 1
    convert h using 1
    field_simp [hA]
  have hdiv := hnum.div hdenom hden
  convert hdiv using 1
  · ext s
    rfl
  · rw [bernoulliPowSol_def]
    field_simp [hden]
    ring

/-- Any complex differentiable branch `y : ℝ → ℂ` with `y t ≠ 0` satisfying
`y(s) ^ M = bernoulliPowSol A B M y₀ s` near `t` solves `y' = A * y + B * y ^ (M + 1)` at `t`. -/
theorem hasDerivAt_of_pow_eq_bernoulliPowSol {A B y₀ : ℂ} {M : ℕ} {t : ℝ} {y : ℝ → ℂ}
    (hA : A ≠ 0) (hM : M ≠ 0)
    (hden : 1 + (B / A) * y₀ ^ M * (1 - Complex.exp (M * A * t)) ≠ 0)
    (hdiff : DifferentiableAt ℝ y t) (hyt : y t ≠ 0)
    (hpow : ∀ᶠ s in nhds t, y s ^ M = bernoulliPowSol A B M y₀ s) :
    HasDerivAt y (A * y t + B * y t ^ (M + 1)) t := by
  have hyM : HasDerivAt (fun s ↦ y s ^ M) ((M : ℂ) * y t ^ (M - 1) * deriv y t) t :=
    hdiff.hasDerivAt.pow M
  have hw := (hasDerivAt_bernoulliPowSol hA hden).congr_of_eventuallyEq hpow
  have heq : (M : ℂ) * y t ^ (M - 1) * deriv y t =
      (M : ℂ) * A * bernoulliPowSol A B M y₀ t + (M : ℂ) * B * bernoulliPowSol A B M y₀ t ^ 2 :=
    hyM.unique hw
  have hwt : y t ^ M = bernoulliPowSol A B M y₀ t := hpow.self_of_nhds
  rw [← hwt] at heq
  have hfac : (M : ℂ) * y t ^ (M - 1) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hM) (pow_ne_zero _ hyt)
  have hsub : y t ^ (M - 1) * y t = y t ^ M := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hM)]
  have hsub2 : y t ^ (M - 1) * y t ^ (M + 1) = (y t ^ M) ^ 2 := by
    rw [← pow_add, ← pow_mul]
    congr 1
    omega
  have hderiv : deriv y t = A * y t + B * y t ^ (M + 1) := by
    apply mul_left_cancel₀ hfac
    rw [heq, mul_add]
    linear_combination -(M : ℂ) * A * hsub - (M : ℂ) * B * hsub2
  exact hderiv ▸ hdiff.hasDerivAt

/-- Counterexample to the printed Case A.1 Bernoulli formula with exponent `-1` instead of
`-1 / M`: at `M = 2`, `A = 1`, `B = 1`, `y₀ = 1`, `t = 0`, the printed function has derivative
`3`, whereas `A * y(0) + B * y(0) ^ (M + 1) = 2`. -/
theorem caseA1_printed_bernoulli_counterexample :
    ∃ (A B y₀ t : ℝ) (M : ℕ),
      let yPrinted : ℝ → ℝ := fun s ↦
        y₀ * Real.exp (A * s) * (1 + (B / A) * y₀ ^ M * (1 - Real.exp (M * A * s)))⁻¹
      A ≠ 0 ∧ B ≠ 0 ∧ 2 ≤ M ∧ y₀ ≠ 0 ∧
      0 < 1 + (B / A) * y₀ ^ M * (1 - Real.exp (M * A * t)) ∧
      yPrinted 0 = y₀ ∧
      ¬ HasDerivAt yPrinted (A * yPrinted t + B * yPrinted t ^ (M + 1)) t := by
  refine ⟨1, 1, 1, 0, 2, by norm_num, by norm_num, le_rfl, by norm_num, by norm_num,
    by simp, ?_⟩
  intro h
  have hnum : HasDerivAt (fun s : ℝ ↦ (1 : ℝ) * Real.exp (1 * s)) 1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (1 : ℝ)).exp.const_mul (1 : ℝ)
  have hden : HasDerivAt
      (fun s : ℝ ↦ (1 : ℝ) + (1 / 1) * (1 : ℝ) ^ 2 * (1 - Real.exp ((2 : ℕ) * 1 * s))) (-2) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).const_mul ((2 : ℕ) * (1 : ℝ))).exp
    have h2 := ((h1.const_sub 1).const_mul (((1 : ℝ) / 1) * 1 ^ 2)).const_add 1
    convert h2 using 1
    · ext s; simp only [id_eq]
    · simp only [id_eq]; norm_num
  have hact : HasDerivAt
      (fun s : ℝ ↦ (1 : ℝ) * Real.exp (1 * s) *
        (1 + (1 / 1) * (1 : ℝ) ^ 2 * (1 - Real.exp ((2 : ℕ) * 1 * s)))⁻¹) 3 0 := by
    have hd := hnum.mul (hden.inv (by norm_num))
    convert hd using 1
    norm_num
  have heq := hact.unique h
  norm_num at heq

end Papers.arxiv_1904_00496

end


module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Danumjaya, K. Balaje, "Discontinuous
   Galerkin Finite Element Methods for 1D Rosenau Equation", arXiv:1911.12795v1,
   https://arxiv.org/abs/1911.12795v1. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_1911_12795.RosenauBounds

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Refutation of Lemma 3.2 and Repaired Second-Derivative Inverse Inequality on `P_1(I_n)^⊥`

This module analyzes Lemma 3.2 (Lemma 3.2, Eq. (3.17), Eq. (3.18)) of
Danumjaya and Balaje (`arXiv:1911.12795v1`, Section 3.2, lines 573–614), which asserts
`C h_n^{-4} ‖v‖_{L^2(I_n)}^2 ≤ ‖v_{xx}‖_{L^2(I_n)}^2` for all `v ∈ P_k(I_n)` by invoking a
norm-equivalence lower bound `C_0 ‖v̂‖_{L^2(0,1)} ≤ ‖v̂_{xx}‖_{L^2(0,1)}`:

1. **Refutation of Lemma 3.2 and Eq. (3.18)**:
   - `lemma1_const_one_counterexample`: `v ≡ 1` fails the bound for every `C > 0` and every cell.
   - `lemma1_linear_counterexample`: `v(x) = x` fails the bound for every `C > 0`, every `k ≥ 1`,
     and every cell.
   - `neq3_18_counterexample`: Eq. (3.18) fails on `(0, 1)` for both `v̂ ≡ 1` and
     `v̂(x) = x`.
   - `not_lemma1_inv_second_deriv`: formal negation of the stated Lemma 3.2 inequality.
2. **Sharp repaired inverse bound on `P_1(I_n)^⊥ ∩ P_k(I_n)`**:
   - `exists_lemma1_repaired_ortho_P1`: on every interval `(c, d)`, for polynomials `p ∈ P_k`
     orthogonal to `P_1(c, d)` (`∫_c^d p = 0` and `∫_c^d t p(t) = 0`), the inverse bound
     `C (d - c)^{-4} ‖p‖_{L^2(c, d)}^2 ≤ ‖p''‖_{L^2(c, d)}^2` holds with `C > 0` depending only on
     `k` (by scaling to `(0, 1)` and compactness of the unit coordinate sphere intersected with the
     two-moment subspace).
   - `exists_lemma1_repaired_broken_ortho_P1`: cellwise corollary on `BrokenHsPolySpace hx s k`.

## Main declarations

* `lemma1_const_one_counterexample`, `lemma1_linear_counterexample`, `not_lemma1_inv_second_deriv`
* `neq3_18_counterexample`
* `exists_lemma1_repaired_ortho_P1`, `exists_lemma1_repaired_broken_ortho_P1`

## Source correspondence

* `main.tex` (`arXiv:1911.12795v1`):
  - Lemma 3.2, Eq. (3.17), Eq. (3.18) (lines 573–614): refuted by
    `lemma1_const_one_counterexample`, `lemma1_linear_counterexample`, `neq3_18_counterexample`,
    `not_lemma1_inv_second_deriv`; sharp orthogonal-to-`P_1` repair in
    `exists_lemma1_repaired_ortho_P1`.

## Formalization notes

* Lemma 3.2 and Eq. (3.18) (`main.tex`, lines 573–614): the lower bound
  `C_0 ‖v̂‖_{L^2(0, 1)} ≤ ‖v̂_{xx}‖_{L^2(0, 1)}` is false because `v̂ ↦ ‖v̂_{xx}‖_{L^2(0, 1)}` is
  only a seminorm with kernel `P_1(0, 1) = span{1, x}`. The bound holds sharply after restricting
  to the `L^2`-orthogonal complement `P_1(I_n)^⊥ ∩ P_k(I_n)` (`exists_lemma1_repaired_ortho_P1`).
-/

public section

noncomputable section

namespace Papers.arxiv_1911_12795

open Filter MeasureTheory NumericalAnalysis.DiscontinuousGalerkin Polynomial Set
open scoped Polynomial

/-! ### 1. Refutation of Lemma 3.2 and Eq. (3.18) -/

private lemma derivative_two_C_one :
    Polynomial.derivative^[2] (Polynomial.C (1 : ℝ)) = 0 := by
  simp

private lemma derivative_two_X :
    Polynomial.derivative^[2] (Polynomial.X : ℝ[X]) = 0 := by
  simp

private lemma setIntegral_Ioo_one (c d : ℝ) (hcd : c < d) :
    ∫ _t in Ioo c d, ((1 : ℝ) ^ 2) = d - c := by
  rw [one_pow, setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hcd.le)]

private lemma setIntegral_Ioo_X_sq_pos {c d : ℝ} (hcd : c < d) :
    0 < ∫ t in Ioo c d, ((Polynomial.X : ℝ[X]).eval t) ^ 2 := by
  have heval : (∫ t in Ioo c d, ((Polynomial.X : ℝ[X]).eval t) ^ 2) = (d ^ 3 - c ^ 3) / 3 := by
    simp only [Polynomial.eval_X]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hcd.le, integral_pow]
    norm_num
  rw [heval]
  have hpoly : d ^ 3 - c ^ 3 = (d - c) * (d ^ 2 + d * c + c ^ 2) := by ring
  have hquad : 0 < d ^ 2 + d * c + c ^ 2 := by
    have h4 : 4 * (d ^ 2 + d * c + c ^ 2) = (2 * d + c) ^ 2 + 3 * c ^ 2 := by ring
    by_contra hle; push Not at hle
    have h2 : (2 * d + c) ^ 2 + 3 * c ^ 2 ≤ 0 := by linarith
    have hc0 : c = 0 := by nlinarith [sq_nonneg (2 * d + c), sq_nonneg c]
    have hd0 : d = 0 := by nlinarith [sq_nonneg (2 * d + c), sq_nonneg c]
    linarith
  have hba : 0 < d - c := sub_pos.mpr hcd
  rw [hpoly]
  positivity

/-- Constant `v ≡ 1` refutes Lemma 3.2 on every cell `I_i` and for every `C > 0`. -/
theorem lemma1_const_one_counterexample {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (i : Fin N) (k : ℕ) {C : ℝ} (hC : 0 < C) :
    let v : ℝ[X] := Polynomial.C 1
    v ∈ Polynomial.degreeLE ℝ k ∧
      ∫ t in Ioo (x i.castSucc) (x i.succ), ((Polynomial.derivative^[2] v).eval t) ^ 2 <
        C * (cellWidth hx i)⁻¹ ^ 4 *
          ∫ t in Ioo (x i.castSucc) (x i.succ), (v.eval t) ^ 2 := by
  refine ⟨?_, ?_⟩
  · rw [Polynomial.mem_degreeLE]
    exact Polynomial.degree_C_le.trans (WithBot.coe_nonneg.mpr (Nat.zero_le _))
  · have hlt := hx.apply_castSucc_lt_succ i
    have hcw := cellWidth_pos hx i
    rw [derivative_two_C_one]
    simp only [Polynomial.eval_zero, zero_pow two_ne_zero, integral_zero, Polynomial.eval_C]
    rw [setIntegral_Ioo_one _ _ hlt]
    positivity

/-- Linear `v(x) = x` refutes Lemma 3.2 for `1 ≤ k`, every cell `I_i`, and every `C > 0`. -/
theorem lemma1_linear_counterexample {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (i : Fin N) {k : ℕ} (hk : 1 ≤ k)
    {C : ℝ} (hC : 0 < C) :
    let v : ℝ[X] := Polynomial.X
    v ∈ Polynomial.degreeLE ℝ k ∧
      ∫ t in Ioo (x i.castSucc) (x i.succ), ((Polynomial.derivative^[2] v).eval t) ^ 2 <
        C * (cellWidth hx i)⁻¹ ^ 4 *
          ∫ t in Ioo (x i.castSucc) (x i.succ), (v.eval t) ^ 2 := by
  refine ⟨?_, ?_⟩
  · rw [Polynomial.mem_degreeLE, Polynomial.degree_X]
    exact_mod_cast hk
  · have hlt := hx.apply_castSucc_lt_succ i
    have hcw := cellWidth_pos hx i
    have hpos := setIntegral_Ioo_X_sq_pos hlt
    rw [derivative_two_X]
    simp only [Polynomial.eval_zero, zero_pow two_ne_zero, integral_zero]
    positivity

/-- Formal negation of Lemma 3.2 (`main.tex:578`) on any subdivision `hx`. -/
theorem not_lemma1_inv_second_deriv {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (k : ℕ) :
    ¬ ∃ C > 0, ∀ i : Fin N, ∀ v ∈ Polynomial.degreeLE ℝ k,
      C * (cellWidth hx i)⁻¹ ^ 4 *
          ∫ t in Ioo (x i.castSucc) (x i.succ), (v.eval t) ^ 2 ≤
        ∫ t in Ioo (x i.castSucc) (x i.succ), ((Polynomial.derivative^[2] v).eval t) ^ 2 := by
  rintro ⟨C, hC, h⟩
  obtain ⟨hv_mem, hlt⟩ := lemma1_const_one_counterexample hx ⟨0, NeZero.pos N⟩ k hC
  exact absurd (h ⟨0, NeZero.pos N⟩ (Polynomial.C 1) hv_mem) (not_le_of_gt hlt)

/-- Explicit refutation of Eq. (3.18) (`C_0 ‖v̂‖_{L²(0, 1)} ≤ ‖v̂_{xx}‖_{L²(0, 1)}`) on the
reference element `(0, 1)` for constant `v̂ ≡ 1` and (when `1 ≤ k`) linear `v̂(x) = x`. -/
theorem neq3_18_counterexample (k : ℕ) :
    (¬ ∃ C₀ > 0, ∀ v ∈ Polynomial.degreeLE ℝ k,
      C₀ * Real.sqrt (∫ t in Ioo (0 : ℝ) 1, (v.eval t) ^ 2) ≤
        Real.sqrt (∫ t in Ioo (0 : ℝ) 1, ((Polynomial.derivative^[2] v).eval t) ^ 2)) ∧
    (∀ C₀ > 0,
      Real.sqrt (∫ t in Ioo (0 : ℝ) 1,
        ((Polynomial.derivative^[2] (Polynomial.C (1 : ℝ))).eval t) ^ 2) <
        C₀ * Real.sqrt (∫ t in Ioo (0 : ℝ) 1, ((Polynomial.C (1 : ℝ)).eval t) ^ 2)) ∧
    (1 ≤ k → ∀ C₀ > 0,
      (Polynomial.X : ℝ[X]) ∈ Polynomial.degreeLE ℝ k ∧
      Real.sqrt (∫ t in Ioo (0 : ℝ) 1,
        ((Polynomial.derivative^[2] (Polynomial.X : ℝ[X])).eval t) ^ 2) <
        C₀ * Real.sqrt (∫ t in Ioo (0 : ℝ) 1, ((Polynomial.X : ℝ[X]).eval t) ^ 2)) := by
  have h1 : ∀ C₀ > 0,
      Real.sqrt (∫ t in Ioo (0 : ℝ) 1,
        ((Polynomial.derivative^[2] (Polynomial.C (1 : ℝ))).eval t) ^ 2) <
        C₀ * Real.sqrt (∫ t in Ioo (0 : ℝ) 1, ((Polynomial.C (1 : ℝ)).eval t) ^ 2) := by
    intro C₀ hC₀
    rw [derivative_two_C_one]
    simp only [Polynomial.eval_zero, zero_pow two_ne_zero, integral_zero, Real.sqrt_zero,
      Polynomial.eval_C]
    rw [setIntegral_Ioo_one 0 1 zero_lt_one]
    positivity
  have hX : 1 ≤ k → ∀ C₀ > 0,
      (Polynomial.X : ℝ[X]) ∈ Polynomial.degreeLE ℝ k ∧
      Real.sqrt (∫ t in Ioo (0 : ℝ) 1,
        ((Polynomial.derivative^[2] (Polynomial.X : ℝ[X])).eval t) ^ 2) <
        C₀ * Real.sqrt (∫ t in Ioo (0 : ℝ) 1, ((Polynomial.X : ℝ[X]).eval t) ^ 2) := by
    intro hk C₀ hC₀
    refine ⟨?_, ?_⟩
    · rw [Polynomial.mem_degreeLE, Polynomial.degree_X]; exact_mod_cast hk
    · have hpos := setIntegral_Ioo_X_sq_pos (c := (0 : ℝ)) (d := 1) zero_lt_one
      rw [derivative_two_X]
      simp only [Polynomial.eval_zero, zero_pow two_ne_zero, integral_zero, Real.sqrt_zero]
      exact mul_pos hC₀ (Real.sqrt_pos.mpr hpos)
  refine ⟨?_, h1, hX⟩
  rintro ⟨C₀, hC₀, h⟩
  have hv_mem : (Polynomial.C (1 : ℝ)) ∈ Polynomial.degreeLE ℝ k := by
    rw [Polynomial.mem_degreeLE]
    exact Polynomial.degree_C_le.trans (WithBot.coe_nonneg.mpr (Nat.zero_le _))
  exact absurd (h _ hv_mem) (not_le_of_gt (h1 C₀ hC₀))

/-! ### 2. Sharp Repaired Inverse Bound on `P_1(I_n)^⊥ ∩ P_k(I_n)` -/

private def polyOfCoeff {k : ℕ} (c : Fin (k + 1) → ℝ) : ℝ[X] :=
  ∑ i : Fin (k + 1), Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)

private lemma polyOfCoeff_coeff {k : ℕ} (c : Fin (k + 1) → ℝ) (i : Fin (k + 1)) :
    (polyOfCoeff c).coeff (i : ℕ) = c i := by
  rw [polyOfCoeff, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Fin.val_inj.ne.mpr hji.symm])
    (fun h ↦ (h (Finset.mem_univ i)).elim)]
  simp

private lemma polyOfCoeff_mem_degreeLE {k : ℕ} (c : Fin (k + 1) → ℝ) :
    polyOfCoeff c ∈ Polynomial.degreeLE ℝ k := by
  rw [Polynomial.mem_degreeLE]
  refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun i _ ↦ ?_)
  refine (Polynomial.degree_mul_le _ _).trans ?_
  have h1 : (Polynomial.C (c i)).degree ≤ (0 : WithBot ℕ) := Polynomial.degree_C_le
  have h2 : (Polynomial.X ^ (i : ℕ) : ℝ[X]).degree ≤ ((i : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_X_pow]
  exact (add_le_add h1 h2).trans (by simp [Nat.le_of_lt_succ i.isLt])

private lemma polyOfCoeff_of_mem_degreeLE {k : ℕ} {p : ℝ[X]} (hp : p ∈ Polynomial.degreeLE ℝ k) :
    polyOfCoeff (fun i : Fin (k + 1) ↦ p.coeff i) = p := by
  rw [polyOfCoeff, Fin.sum_univ_eq_sum_range (fun i ↦ Polynomial.C (p.coeff i) * Polynomial.X ^ i)]
  exact (p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le
    (Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hp)))).symm

private lemma polyOfCoeff_smul {k : ℕ} (r : ℝ) (c : Fin (k + 1) → ℝ) :
    polyOfCoeff (r • c) = Polynomial.C r * polyOfCoeff c := by
  simp only [polyOfCoeff, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.C_mul, mul_assoc]

private def affinePullback (c d : ℝ) (p : ℝ[X]) : ℝ[X] :=
  p.comp (Polynomial.C c + Polynomial.C (d - c) * Polynomial.X)

private lemma affinePullback_mem_degreeLE {k : ℕ} {c d : ℝ} {p : ℝ[X]}
    (hp : p ∈ Polynomial.degreeLE ℝ k) :
    affinePullback c d p ∈ Polynomial.degreeLE ℝ k := by
  rw [Polynomial.mem_degreeLE] at hp ⊢
  have hlin : (Polynomial.C c + Polynomial.C (d - c) * Polynomial.X).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans
      (max_le (by simp) (by simpa using Polynomial.natDegree_C_mul_X_pow_le (d - c) 1))
  exact Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr
    (Polynomial.natDegree_comp_le.trans ((Nat.mul_le_mul_left _ hlin).trans
      (by simpa using Polynomial.natDegree_le_of_degree_le hp))))

private lemma eval_affinePullback (c d : ℝ) (p : ℝ[X]) (u : ℝ) :
    (affinePullback c d p).eval u = p.eval (c + (d - c) * u) := by
  simp [affinePullback]

private lemma derivative_affinePullback (c d : ℝ) (p : ℝ[X]) :
    Polynomial.derivative (affinePullback c d p) =
      Polynomial.C (d - c) * affinePullback c d (Polynomial.derivative p) := by
  dsimp only [affinePullback]
  rw [Polynomial.derivative_comp, Polynomial.derivative_add,
    Polynomial.derivative_C, zero_add, Polynomial.derivative_mul, Polynomial.derivative_C,
    zero_mul, zero_add, Polynomial.derivative_X, mul_one, mul_comm]

private lemma iterate_two_derivative_affinePullback (c d : ℝ) (p : ℝ[X]) (u : ℝ) :
    (Polynomial.derivative^[2] (affinePullback c d p)).eval u =
      (d - c) ^ 2 * (Polynomial.derivative^[2] p).eval (c + (d - c) * u) := by
  rw [Function.iterate_succ, Function.comp_apply, Function.iterate_one]
  rw [derivative_affinePullback, Polynomial.derivative_C_mul, derivative_affinePullback,
    ← mul_assoc, ← Polynomial.C_mul, Polynomial.eval_mul, Polynomial.eval_C, eval_affinePullback]
  dsimp only [Function.comp_apply]
  ring

private lemma setIntegral_Ioo_affine_pullback {c d : ℝ} (hcd : c < d) (f : ℝ → ℝ) :
    ∫ u in Ioo (0 : ℝ) 1, f (c + (d - c) * u) = (d - c)⁻¹ * ∫ t in Ioo c d, f t := by
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le hcd.le]
  simpa [add_comm, mul_comm, smul_eq_mul] using
    intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := 1) f (sub_ne_zero.mpr hcd.ne') c

private def unitMoment0 {k : ℕ} (c : Fin (k + 1) → ℝ) : ℝ :=
  ∑ i : Fin (k + 1), c i / ((i : ℝ) + 1)

private def unitMoment1 {k : ℕ} (c : Fin (k + 1) → ℝ) : ℝ :=
  ∑ i : Fin (k + 1), c i / ((i : ℝ) + 2)

private def unitL2Form {k : ℕ} (c : Fin (k + 1) → ℝ) : ℝ :=
  ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), c i * c j / ((i : ℝ) + (j : ℝ) + 1)

private def unitD2Coeff {k : ℕ} (c : Fin (k + 1) → ℝ) (i : Fin (k + 1)) : ℝ :=
  ∑ j : Fin (k + 1), c j * (Polynomial.derivative^[2] (Polynomial.X ^ (j : ℕ) : ℝ[X])).coeff i

private def unitD2Form {k : ℕ} (c : Fin (k + 1) → ℝ) : ℝ :=
  unitL2Form (unitD2Coeff c)

private lemma setIntegral_Ioo_unit_polyOfCoeff {k : ℕ} (c : Fin (k + 1) → ℝ) :
    ∫ u in Ioo (0 : ℝ) 1, (polyOfCoeff c).eval u = unitMoment0 c := by
  have hexp : ∀ u : ℝ, (polyOfCoeff c).eval u =
      ∑ i : Fin (k + 1), c i * u ^ (i : ℕ) := fun u ↦ by
    rw [polyOfCoeff, ← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  have hint : ∀ i : Fin (k + 1),
      IntegrableOn (fun u : ℝ ↦ c i * u ^ (i : ℕ)) (Ioo 0 1) volume := fun i ↦
    (continuous_const.mul (continuous_pow _)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [integral_congr_ae (ae_of_all _ hexp), integral_finsetSum _ fun i _ ↦ hint i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, integral_pow, one_pow,
    zero_pow (Nat.succ_ne_zero _), sub_zero]
  ring

private lemma setIntegral_Ioo_unit_mul_polyOfCoeff {k : ℕ} (c : Fin (k + 1) → ℝ) :
    ∫ u in Ioo (0 : ℝ) 1, u * (polyOfCoeff c).eval u = unitMoment1 c := by
  have hexp : ∀ u : ℝ, u * (polyOfCoeff c).eval u =
      ∑ i : Fin (k + 1), c i * u ^ ((i : ℕ) + 1) := fun u ↦ by
    rw [polyOfCoeff, ← Polynomial.coe_evalRingHom, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [pow_succ]; ring
  have hint : ∀ i : Fin (k + 1),
      IntegrableOn (fun u : ℝ ↦ c i * u ^ ((i : ℕ) + 1)) (Ioo 0 1) volume := fun i ↦
    (continuous_const.mul (continuous_pow _)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [integral_congr_ae (ae_of_all _ hexp), integral_finsetSum _ fun i _ ↦ hint i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, integral_pow, one_pow,
    zero_pow (Nat.succ_ne_zero _), sub_zero]
  push_cast; ring

private lemma setIntegral_Ioo_unit_polyOfCoeff_sq {k : ℕ} (c : Fin (k + 1) → ℝ) :
    ∫ u in Ioo (0 : ℝ) 1, ((polyOfCoeff c).eval u) ^ 2 = unitL2Form c := by
  have hexp : ∀ u : ℝ, ((polyOfCoeff c).eval u) ^ 2 =
      ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), c i * c j * u ^ ((i : ℕ) + (j : ℕ)) := fun u ↦ by
    rw [polyOfCoeff, ← Polynomial.coe_evalRingHom, map_sum]
    simp only [map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C,
      Polynomial.eval_X, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [pow_add]; ring
  have hint : ∀ i j : Fin (k + 1),
      IntegrableOn (fun u : ℝ ↦ c i * c j * u ^ ((i : ℕ) + (j : ℕ))) (Ioo 0 1) volume :=
    fun _ _ ↦ (continuous_const.mul (continuous_pow _)).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  rw [integral_congr_ae (ae_of_all _ hexp),
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hint i j]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, integral_pow, one_pow,
    zero_pow (Nat.succ_ne_zero _), sub_zero]
  push_cast; ring

private lemma polyOfCoeff_unitD2Coeff {k : ℕ} (c : Fin (k + 1) → ℝ) :
    polyOfCoeff (unitD2Coeff c) = Polynomial.derivative^[2] (polyOfCoeff c) := by
  have hmem : Polynomial.derivative^[2] (polyOfCoeff c) ∈ Polynomial.degreeLE ℝ k := by
    rw [Polynomial.mem_degreeLE]
    refine (Polynomial.degree_derivative_le.trans Polynomial.degree_derivative_le).trans ?_
    exact Polynomial.mem_degreeLE.mp (polyOfCoeff_mem_degreeLE c)
  rw [← polyOfCoeff_of_mem_degreeLE hmem]
  congr 1
  ext i
  rw [unitD2Coeff, polyOfCoeff]
  have hd2_sum : ∀ (S : Finset (Fin (k + 1))) (F : Fin (k + 1) → ℝ[X]),
      Polynomial.derivative^[2] (∑ j ∈ S, F j) =
        ∑ j ∈ S, Polynomial.derivative^[2] (F j) := fun S F ↦ by
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, map_sum]
  rw [hd2_sum, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hd2_C : ∀ (a : ℝ) (P : ℝ[X]),
      Polynomial.derivative^[2] (Polynomial.C a * P) =
        Polynomial.C a * Polynomial.derivative^[2] P := fun a P ↦ by
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
      Polynomial.derivative_C_mul]
  rw [hd2_C, Polynomial.coeff_C_mul]

private lemma setIntegral_Ioo_unit_deriv2_sq {k : ℕ} (c : Fin (k + 1) → ℝ) :
    ∫ u in Ioo (0 : ℝ) 1, ((Polynomial.derivative^[2] (polyOfCoeff c)).eval u) ^ 2 =
      unitD2Form c := by
  rw [← polyOfCoeff_unitD2Coeff c, setIntegral_Ioo_unit_polyOfCoeff_sq, unitD2Form]

private lemma eq_zero_of_setIntegral_Ioo_poly_sq_eq_zero {p : ℝ[X]}
    (hz : ∫ u in Ioo (0 : ℝ) 1, (p.eval u) ^ 2 = 0) : p = 0 := by
  by_contra hpne
  have hct : Continuous (fun u : ℝ ↦ (p.eval u) ^ 2) :=
    (continuous_pow 2).comp p.differentiable.continuous
  have hae : (fun u : ℝ ↦ (p.eval u) ^ 2) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      (hct.integrableOn_Icc.mono_set Ioo_subset_Icc_self)).mp hz
  exact (Ioo_infinite (zero_lt_one (α := ℝ)))
    (p.roots.toFinset.finite_toSet.subset fun u hu ↦
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpne).mpr (sq_eq_zero_iff.mp
        (Measure.eqOn_open_of_ae_eq hae isOpen_Ioo hct.continuousOn continuousOn_const hu))))

private lemma eq_zero_of_unitD2_moments_zero {k : ℕ} (c : Fin (k + 1) → ℝ)
    (hm0 : unitMoment0 c = 0) (hm1 : unitMoment1 c = 0) (hd2 : unitD2Form c = 0) :
    c = 0 := by
  rw [← setIntegral_Ioo_unit_deriv2_sq c] at hd2
  have hd2_poly : Polynomial.derivative^[2] (polyOfCoeff c) = 0 :=
    eq_zero_of_setIntegral_Ioo_poly_sq_eq_zero hd2
  have hd1_deg : (Polynomial.derivative (polyOfCoeff c)).natDegree = 0 :=
    Polynomial.derivative_eq_zero.mp hd2_poly
  obtain ⟨a₁, ha₁⟩ := Polynomial.natDegree_eq_zero.mp hd1_deg
  have hd_sub : Polynomial.derivative (polyOfCoeff c - Polynomial.C a₁ * Polynomial.X) = 0 := by
    rw [Polynomial.derivative_sub, Polynomial.derivative_C_mul_X, ← ha₁, sub_self]
  obtain ⟨a₀, ha₀⟩ := Polynomial.natDegree_eq_zero.mp
    (Polynomial.derivative_eq_zero.mp hd_sub)
  have hlin : polyOfCoeff c = Polynomial.C a₀ + Polynomial.C a₁ * Polynomial.X := by
    linear_combination -ha₀
  have hsq_eq : ∫ u in Ioo (0 : ℝ) 1, ((polyOfCoeff c).eval u) ^ 2 =
      a₀ * unitMoment0 c + a₁ * unitMoment1 c := by
    have hpt : ∀ u : ℝ, ((polyOfCoeff c).eval u) ^ 2 =
        a₀ * (polyOfCoeff c).eval u + a₁ * (u * (polyOfCoeff c).eval u) := fun u ↦ by
      have hval : (polyOfCoeff c).eval u = a₀ + a₁ * u := by rw [hlin]; simp
      rw [sq]
      conv_lhs => lhs; rw [hval]
      ring
    have hint0 : IntegrableOn (fun u ↦ a₀ * (polyOfCoeff c).eval u) (Ioo 0 1) volume :=
      (continuous_const.mul (polyOfCoeff c).continuous).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    have hint1 : IntegrableOn (fun u ↦ a₁ * (u * (polyOfCoeff c).eval u)) (Ioo 0 1) volume :=
      (continuous_const.mul
        (continuous_id.mul (polyOfCoeff c).continuous)).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    rw [integral_congr_ae (ae_of_all _ hpt), integral_add hint0 hint1, integral_const_mul,
      integral_const_mul, setIntegral_Ioo_unit_polyOfCoeff, setIntegral_Ioo_unit_mul_polyOfCoeff]
  rw [hm0, hm1, mul_zero, mul_zero, add_zero] at hsq_eq
  have hp0 : polyOfCoeff c = 0 := eq_zero_of_setIntegral_Ioo_poly_sq_eq_zero hsq_eq
  ext i
  rw [← polyOfCoeff_coeff c i, hp0, Polynomial.coeff_zero]
  rfl

private lemma unitMoment0_smul {k : ℕ} (r : ℝ) (c : Fin (k + 1) → ℝ) :
    unitMoment0 (r • c) = r * unitMoment0 c := by
  simp only [unitMoment0, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma unitMoment1_smul {k : ℕ} (r : ℝ) (c : Fin (k + 1) → ℝ) :
    unitMoment1 (r • c) = r * unitMoment1 c := by
  simp only [unitMoment1, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma unitL2Form_smul {k : ℕ} (r : ℝ) (c : Fin (k + 1) → ℝ) :
    unitL2Form (r • c) = r ^ 2 * unitL2Form c := by
  simp only [unitL2Form, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma unitD2Form_smul {k : ℕ} (r : ℝ) (c : Fin (k + 1) → ℝ) :
    unitD2Form (r • c) = r ^ 2 * unitD2Form c := by
  have hcoeff : unitD2Coeff (r • c) = r • unitD2Coeff c := by
    ext i
    simp only [unitD2Coeff, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [unitD2Form, hcoeff, unitL2Form_smul, unitD2Form]

private lemma exists_unit_ortho_P1_const (k : ℕ) :
    ∃ C > 0, ∀ c : Fin (k + 1) → ℝ, unitMoment0 c = 0 → unitMoment1 c = 0 →
      C * unitL2Form c ≤ unitD2Form c := by
  let S : Set (Fin (k + 1) → ℝ) :=
    Metric.sphere (0 : Fin (k + 1) → ℝ) 1 ∩ {c | unitMoment0 c = 0 ∧ unitMoment1 c = 0}
  have hm0_cont : Continuous (unitMoment0 (k := k)) := by unfold unitMoment0; fun_prop
  have hm1_cont : Continuous (unitMoment1 (k := k)) := by unfold unitMoment1; fun_prop
  have hl2_cont : Continuous (unitL2Form (k := k)) := by unfold unitL2Form; fun_prop
  have hd2_cont : Continuous (unitD2Form (k := k)) := by
    unfold unitD2Form unitL2Form unitD2Coeff; fun_prop
  by_cases hS : S.Nonempty
  · have hclosed : IsClosed {c : Fin (k + 1) → ℝ | unitMoment0 c = 0 ∧ unitMoment1 c = 0} :=
      (isClosed_eq hm0_cont continuous_const).inter (isClosed_eq hm1_cont continuous_const)
    have hcomp : IsCompact S := (isCompact_sphere (0 : Fin (k + 1) → ℝ) 1).inter_right hclosed
    obtain ⟨c₂, hc₂S, hc₂_min⟩ := hcomp.exists_isMinOn hS hd2_cont.continuousOn
    obtain ⟨c₁, hc₁S, hc₁_max⟩ := hcomp.exists_isMaxOn hS hl2_cont.continuousOn
    have hd2_pos : 0 < unitD2Form c₂ := by
      have hnn : 0 ≤ unitD2Form c₂ := by
        rw [← setIntegral_Ioo_unit_deriv2_sq c₂]
        exact integral_nonneg fun _ ↦ sq_nonneg _
      refine lt_of_le_of_ne hnn fun h0 ↦ ?_
      have hc0 := eq_zero_of_unitD2_moments_zero c₂ hc₂S.2.1 hc₂S.2.2 h0.symm
      have hc2_norm := hc₂S.1
      simp [hc0] at hc2_norm
    have hl2_pos : 0 < unitL2Form c₁ := by
      have hne : c₁ ≠ 0 := by
        intro h0; have hc1_norm := hc₁S.1; simp [h0] at hc1_norm
      have hpne : polyOfCoeff c₁ ≠ 0 := fun hp0 ↦ hne (by
        ext i; rw [← polyOfCoeff_coeff c₁ i, hp0, Polynomial.coeff_zero]; rfl)
      have hnn : 0 ≤ unitL2Form c₁ := by
        rw [← setIntegral_Ioo_unit_polyOfCoeff_sq c₁]
        exact integral_nonneg fun _ ↦ sq_nonneg _
      exact lt_of_le_of_ne hnn fun h0 ↦
        hpne (eq_zero_of_setIntegral_Ioo_poly_sq_eq_zero
          ((setIntegral_Ioo_unit_polyOfCoeff_sq c₁).trans h0.symm))
    set C := unitD2Form c₂ / unitL2Form c₁
    refine ⟨C, div_pos hd2_pos hl2_pos, fun c hm0 hm1 ↦ ?_⟩
    by_cases hc0 : c = 0
    · simp [hc0, unitL2Form, unitD2Form, unitD2Coeff]
    · have hn : 0 < ‖c‖ := norm_pos_iff.mpr hc0
      have hmem : ‖c‖⁻¹ • c ∈ S := by
        refine ⟨by simp [norm_smul, inv_mul_cancel₀ hn.ne'], ?_, ?_⟩
        · rw [unitMoment0_smul, hm0, mul_zero]
        · rw [unitMoment1_smul, hm1, mul_zero]
      have hmin := hc₂_min hmem
      have hmax := hc₁_max hmem
      have hunit_le : C * unitL2Form (‖c‖⁻¹ • c) ≤ unitD2Form (‖c‖⁻¹ • c) := by
        calc C * unitL2Form (‖c‖⁻¹ • c)
            ≤ C * unitL2Form c₁ := mul_le_mul_of_nonneg_left hmax (div_pos hd2_pos hl2_pos).le
          _ = unitD2Form c₂ := div_mul_cancel₀ _ hl2_pos.ne'
          _ ≤ unitD2Form (‖c‖⁻¹ • c) := hmin
      rw [unitL2Form_smul, unitD2Form_smul] at hunit_le
      have hmul := mul_le_mul_of_nonneg_left hunit_le (sq_nonneg ‖c‖)
      have hcan : ‖c‖ ^ 2 * ((‖c‖⁻¹) ^ 2) = 1 := by field_simp [hn.ne']
      calc C * unitL2Form c
          = C * (‖c‖ ^ 2 * (‖c‖⁻¹) ^ 2 * unitL2Form c) := by rw [hcan, one_mul]
        _ = ‖c‖ ^ 2 * (C * ((‖c‖⁻¹) ^ 2 * unitL2Form c)) := by ring
        _ ≤ ‖c‖ ^ 2 * ((‖c‖⁻¹) ^ 2 * unitD2Form c) := hmul
        _ = (‖c‖ ^ 2 * (‖c‖⁻¹) ^ 2) * unitD2Form c := by ring
        _ = unitD2Form c := by rw [hcan, one_mul]
  · refine ⟨1, one_pos, fun c hm0 hm1 ↦ ?_⟩
    have hc0 : c = 0 := by
      by_contra hne
      have hn : 0 < ‖c‖ := norm_pos_iff.mpr hne
      exact hS ⟨‖c‖⁻¹ • c, by simp [norm_smul, inv_mul_cancel₀ hn.ne'],
        by rw [unitMoment0_smul, hm0, mul_zero],
        by rw [unitMoment1_smul, hm1, mul_zero]⟩
    simp [hc0, unitL2Form, unitD2Form, unitD2Coeff]

/-- **Sharp repaired Lemma 3.2 on `P_1(I_n)^⊥ ∩ P_k(I_n)`**: for every `k : ℕ`, there exists
`C > 0` depending only on `k` such that for every interval `(c, d)` (`c < d`) and every
`p ∈ Polynomial.degreeLE ℝ k` orthogonal to `P_1(c, d)` (`∫_c^d p = 0` and `∫_c^d t p(t) = 0`),
`C (d - c)⁻¹ ^ 4 ∫_c^d p(t)^2 dt ≤ ∫_c^d (p''(t))^2 dt`. -/
theorem exists_lemma1_repaired_ortho_P1 (k : ℕ) :
    ∃ C > 0, ∀ {c d : ℝ}, c < d → ∀ p ∈ Polynomial.degreeLE ℝ k,
      (∫ t in Ioo c d, p.eval t) = 0 →
      (∫ t in Ioo c d, t * p.eval t) = 0 →
      C * (d - c)⁻¹ ^ 4 * ∫ t in Ioo c d, (p.eval t) ^ 2 ≤
        ∫ t in Ioo c d, ((Polynomial.derivative^[2] p).eval t) ^ 2 := by
  obtain ⟨C, hC_pos, hunit⟩ := exists_unit_ortho_P1_const k
  refine ⟨C, hC_pos, fun {c d} hcd p hp hp0 hp1 ↦ ?_⟩
  have hdc : 0 < d - c := sub_pos.mpr hcd
  set q := affinePullback c d p
  have hq_deg : q ∈ Polynomial.degreeLE ℝ k := affinePullback_mem_degreeLE hp
  set coef : Fin (k + 1) → ℝ := fun i ↦ q.coeff i
  have hcoef : polyOfCoeff coef = q := polyOfCoeff_of_mem_degreeLE hq_deg
  have hq0 : unitMoment0 coef = 0 := by
    rw [← setIntegral_Ioo_unit_polyOfCoeff, hcoef]
    dsimp only [q]
    simp_rw [eval_affinePullback]
    rw [setIntegral_Ioo_affine_pullback hcd p.eval, hp0, mul_zero]
  have hq1 : unitMoment1 coef = 0 := by
    rw [← setIntegral_Ioo_unit_mul_polyOfCoeff, hcoef]
    have haff : ∫ u in Ioo (0 : ℝ) 1, (c + (d - c) * u) * p.eval (c + (d - c) * u) =
        (d - c)⁻¹ * ∫ t in Ioo c d, t * p.eval t :=
      setIntegral_Ioo_affine_pullback hcd (fun t ↦ t * p.eval t)
    have hsplit : (∫ u in Ioo (0 : ℝ) 1, (c + (d - c) * u) * q.eval u) =
        c * (∫ u in Ioo (0 : ℝ) 1, q.eval u) +
          (d - c) * (∫ u in Ioo (0 : ℝ) 1, u * q.eval u) := by
      have hint0 : IntegrableOn (fun u ↦ c * q.eval u) (Ioo 0 1) volume :=
        (continuous_const.mul q.continuous).integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have hint1 : IntegrableOn (fun u ↦ (d - c) * (u * q.eval u)) (Ioo 0 1) volume :=
        (continuous_const.mul (continuous_id.mul q.continuous)).integrableOn_Icc.mono_set
          Ioo_subset_Icc_self
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add hint0 hint1]
      refine integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
    have haff' : ∫ u in Ioo (0 : ℝ) 1, (c + (d - c) * u) * q.eval u =
        (d - c)⁻¹ * ∫ t in Ioo c d, t * p.eval t := by
      dsimp only [q]
      simpa only [eval_affinePullback] using haff
    rw [haff', hp1, mul_zero] at hsplit
    have hq0_int : ∫ u in Ioo (0 : ℝ) 1, q.eval u = 0 := by
      rw [← hcoef, setIntegral_Ioo_unit_polyOfCoeff, hq0]
    rw [hq0_int, mul_zero, zero_add] at hsplit
    exact (mul_eq_zero.mp hsplit.symm).resolve_left hdc.ne'
  have hbd := hunit coef hq0 hq1
  rw [← setIntegral_Ioo_unit_polyOfCoeff_sq, ← setIntegral_Ioo_unit_deriv2_sq, hcoef] at hbd
  have hL : ∫ u in Ioo (0 : ℝ) 1, (q.eval u) ^ 2 =
      (d - c)⁻¹ * ∫ t in Ioo c d, (p.eval t) ^ 2 := by
    dsimp only [q]
    simp_rw [eval_affinePullback]
    exact setIntegral_Ioo_affine_pullback hcd (fun t ↦ (p.eval t) ^ 2)
  have hR : ∫ u in Ioo (0 : ℝ) 1, ((Polynomial.derivative^[2] q).eval u) ^ 2 =
      (d - c) ^ 3 * ∫ t in Ioo c d, ((Polynomial.derivative^[2] p).eval t) ^ 2 := by
    dsimp only [q]
    simp_rw [iterate_two_derivative_affinePullback, mul_pow]
    rw [integral_const_mul, setIntegral_Ioo_affine_pullback hcd
      (fun t ↦ ((Polynomial.derivative^[2] p).eval t) ^ 2)]
    field_simp [hdc.ne']
  rw [hL, hR] at hbd
  have hmul := mul_le_mul_of_nonneg_left hbd (pow_nonneg (inv_nonneg.mpr hdc.le) 3)
  have hcan : (d - c)⁻¹ ^ 3 * ((d - c) ^ 3 *
      ∫ t in Ioo c d, ((Polynomial.derivative^[2] p).eval t) ^ 2) =
      ∫ t in Ioo c d, ((Polynomial.derivative^[2] p).eval t) ^ 2 := by
    field_simp [hdc.ne']
  have hpow4 : (d - c)⁻¹ ^ 3 * (C * ((d - c)⁻¹ * ∫ t in Ioo c d, (p.eval t) ^ 2)) =
      C * (d - c)⁻¹ ^ 4 * ∫ t in Ioo c d, (p.eval t) ^ 2 := by ring
  linarith [hmul, hcan, hpow4]

/-- Cellwise corollary of `exists_lemma1_repaired_ortho_P1` on `BrokenHsPolySpace hx s k`:
for `v ∈ BrokenHsPolySpace hx s k` (`5 / 2 < s`) orthogonal to `P_1(I_i)` on every cell `I_i`,
`∑_i C (h_i)⁻¹ ^ 4 ∫_{I_i} v^2 ≤ ∑_i ∫_{I_i} (v'')^2`. -/
theorem exists_lemma1_repaired_broken_ortho_P1 (k : ℕ) :
    ∃ C > 0, ∀ {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
      (hx : Order.IsStrictIntervalSubdivision x a b) {s : ℝ} (_hs : 5 / 2 < s)
      (v : BrokenHsPolySpace hx s k),
      (∀ (i : Fin N) (q : ℝ[X]), q ∈ Polynomial.degreeLE ℝ 1 →
        ∫ t in Ioo (x i.castSucc) (x i.succ), v.1.1 t * q.eval t = 0) →
      (∑ i : Fin N, C * (cellWidth hx i)⁻¹ ^ 4 *
          ∫ t in Ioo (x i.castSucc) (x i.succ), (v.1.1 t) ^ 2) ≤
        ∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
          (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2
            (brokenCell hx i v.1).1 t) ^ 2 := by
  obtain ⟨C, hC_pos, hrep⟩ := exists_lemma1_repaired_ortho_P1 k
  refine ⟨C, hC_pos, fun {N a b x} hx {s} hs v horth ↦ Finset.sum_le_sum fun i _ ↦ ?_⟩
  have hs0 : 0 ≤ s := by linarith
  have hlt := hx.apply_castSucc_lt_succ i
  obtain ⟨P, hP⟩ := brokenPolyOfTuple_surjective hx s k v
  have hae0 : (v.1.1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (x i.castSucc) (x i.succ))]
      fun t ↦ (P i).1.eval t := by
    rw [← hP]
    have h0 := wkpIntervalDeriv_brokenPolyOfTuple_ae_eq hx hs0 (j := 0) (by linarith) P i
    rw [wkpIntervalDeriv_zero, TauCeti.Wkp.valueL_apply] at h0
    exact (brokenCell_value_ae_eq hx i (brokenPolyOfTuple hx s k P).1).symm.trans h0
  have hae2 : (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2
      (brokenCell hx i v.1).1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (x i.castSucc) (x i.succ))]
      fun t ↦ (Polynomial.derivative^[2] (P i).1).eval t := by
    rw [← hP]
    exact wkpIntervalDeriv_brokenPolyOfTuple_ae_eq hx hs0 (j := 2) (by norm_num; linarith) P i
  have hm0 : ∫ t in Ioo (x i.castSucc) (x i.succ), (P i).1.eval t = 0 := by
    have hq1 : (Polynomial.C (1 : ℝ)) ∈ Polynomial.degreeLE ℝ 1 := by
      rw [Polynomial.mem_degreeLE]
      exact Polynomial.degree_C_le.trans (WithBot.coe_nonneg.mpr (Nat.zero_le _))
    have h0 := horth i (Polynomial.C 1) hq1
    refine (integral_congr_ae (hae0.symm.mono fun t ht ↦ ?_)).trans h0
    dsimp only at ht ⊢; rw [← ht, Polynomial.eval_C, mul_one]
  have hm1 : ∫ t in Ioo (x i.castSucc) (x i.succ), t * (P i).1.eval t = 0 := by
    have hqX : (Polynomial.X : ℝ[X]) ∈ Polynomial.degreeLE ℝ 1 := by
      rw [Polynomial.mem_degreeLE, Polynomial.degree_X]
    have h0 := horth i Polynomial.X hqX
    refine (integral_congr_ae (hae0.symm.mono fun t ht ↦ ?_)).trans h0
    dsimp only at ht ⊢; rw [ht, Polynomial.eval_X, mul_comm]
  have hcell := hrep hlt (P i).1 (P i).2 hm0 hm1
  have hl2_eq : ∫ t in Ioo (x i.castSucc) (x i.succ), (v.1.1 t) ^ 2 =
      ∫ t in Ioo (x i.castSucc) (x i.succ), ((P i).1.eval t) ^ 2 :=
    integral_congr_ae (hae0.mono fun t ht ↦ congrArg (· ^ 2) ht)
  have hd2_eq : ∫ t in Ioo (x i.castSucc) (x i.succ),
      (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i v.1).1 t) ^ 2 =
      ∫ t in Ioo (x i.castSucc) (x i.succ), ((Polynomial.derivative^[2] (P i).1).eval t) ^ 2 :=
    integral_congr_ae (hae2.mono fun t ht ↦ congrArg (· ^ 2) ht)
  rw [hl2_eq, hd2_eq, cellWidth_def]
  exact hcell

end Papers.arxiv_1911_12795

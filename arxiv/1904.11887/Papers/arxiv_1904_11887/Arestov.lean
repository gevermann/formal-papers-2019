module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Erdélyi, "Arestov's theorems on
   Bernstein's inequality", arXiv:1904.11887v1, https://arxiv.org/abs/1904.11887. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1904_11887.CircleIntegrals
public import Papers.arxiv_1904_11887.Lemmas

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.Algebra.Polynomial.Laurent.Polynomial

/-!
# Arestov's Theorems on Bernstein's Inequality in $L_p$ for All $p \ge 0$

This module formalizes Section 3 and the main theorems of Section 1 of Tamás Erdélyi,
*Arestov's theorems on Bernstein's inequality* (`arXiv:1904.11887v1`), proving Arestov's extension
of Bernstein's derivative inequality to the Mahler measure ($p = 0$), the positive-part
logarithmic integral ($\log^+$), and all $L^p$ unit-circle means ($p > 0$), together with
Bernstein's $L^\infty$ inequality, algebraic-polynomial corollaries, and sharpness / non-vacuity.
All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1904_11887.trigMahlerMeasure_eq_norm_coeff_of_roots_mem_closedDisk`,
  `arestov_mahlerMeasure_eq_of_roots_mem_closedDisk`: closed-disk Mahler measure formulas.
- `Papers.arxiv_1904_11887.blaschkeReflectedPoly`, `blaschkeReflectedTrigPoly`: Blaschke
  reflection of exterior roots preserving unit-circle modulus.
- `Papers.arxiv_1904_11887.arestov_mahlerMeasure`, `arestov_log_integral_iff`,
  `arestov_log_circleAverage`, `arestov_log_integral`: Arestov's $L^0$ Mahler-measure inequality.
- `Papers.arxiv_1904_11887.arestov_posLog_circleAverage`, `arestov_posLog_integral`:
  positive-part logarithmic ($\log^+$) unit-circle inequality.
- `Papers.arxiv_1904_11887.arestov_rpow_circleAverage`, `arestov_rpow_integral`,
  `arestov_circleLpNorm`: Arestov's $L^p$ inequality for all $p > 0$.
- `Papers.arxiv_1904_11887.bernstein_circleSupNorm`, `mahler_inequality_polynomial`,
  `arestov_circleLpNorm_polynomial`, `bernstein_circleSupNorm_polynomial`: $L^\infty$ and
  algebraic-polynomial bounds.

## Source correspondence

Corresponds to Section 1 (`lines 69–111`) and Section 3 (`lines 166–224`) of `main.tex`:
- Bernstein's $L^\infty$ and Mahler's inequalities (`lines 69–70`, `81–84`):
  `bernstein_circleSupNorm`, `mahler_inequality_polynomial`, `arestov_circleLpNorm_polynomial`
- Theorem 1.1 (`lines 93–99`, `168–192`): `blaschkeReflectedPoly`, `blaschkeReflectedTrigPoly`,
  `arestov_mahlerMeasure`, `arestov_log_integral_iff`, `arestov_log_integral`
- Theorem 1.2 (`lines 101–105`, `194–207`): `arestov_posLog_circleAverage`,
  `arestov_posLog_integral`
- Theorem 1.3 (`lines 107–111`, `209–223`): `arestov_rpow_circleAverage`, `arestov_circleLpNorm`
-/

public section

namespace Papers.arxiv_1904_11887

open Complex LaurentPolynomial MeasureTheory Metric Real Set
open scoped Polynomial LaurentPolynomial Real Interval

/-! ### Closed-disk root case for the Mahler measure -/

private lemma multiset_prod_max_one_norm_eq_one {M : Multiset ℂ}
    (hM : ∀ w ∈ M, w ∈ Metric.closedBall (0 : ℂ) 1) :
    (M.map fun a ↦ max 1 ‖a‖).prod = 1 := by
  refine Multiset.prod_eq_one fun x hx ↦ ?_
  rcases Multiset.mem_map.mp hx with ⟨w, hw, rfl⟩
  exact max_eq_left (by simpa [Metric.mem_closedBall, dist_zero_right] using hM w hw)

/-- When $T \in \mathcal{T}_n^c$ has $T_n \neq 0$ and all roots of `associatedPoly n T` lie in
$\overline{D}$, `trigMahlerMeasure T = ‖T.coeff n‖`. -/
theorem trigMahlerMeasure_eq_norm_coeff_of_roots_mem_closedDisk {n : ℕ} {T : LaurentPolynomial ℂ}
    (hT : T ∈ trigPolySubmodule n) (hc : T.coeff (n : ℤ) ≠ 0)
    (hroots : ∀ w ∈ (associatedPoly n T).roots, w ∈ Metric.closedBall (0 : ℂ) 1) :
    trigMahlerMeasure T = ‖T.coeff (n : ℤ)‖ := by
  rw [trigMahlerMeasure_eq_leadingCoeff_mul_prod_roots hT hc,
    multiset_prod_max_one_norm_eq_one hroots, mul_one]

/-- When $0 < n$, $T \in \mathcal{T}_n^c$ has $T_n \neq 0$, and all roots of `associatedPoly n T`
lie in $\overline{D}$, `trigMahlerMeasure (derivative T) = n * ‖T.coeff n‖`. -/
theorem trigMahlerMeasure_derivative_eq_of_roots_mem_closedDisk {n : ℕ} (hn : 0 < n)
    {T : LaurentPolynomial ℂ} (hT : T ∈ trigPolySubmodule n) (hc : T.coeff (n : ℤ) ≠ 0)
    (hroots : ∀ w ∈ (associatedPoly n T).roots, w ∈ Metric.closedBall (0 : ℂ) 1) :
    trigMahlerMeasure (derivative T) = (n : ℝ) * ‖T.coeff (n : ℤ)‖ := by
  have hroots' := roots_associatedPoly_T_one_mul_derivative_mem_closedBall hn zero_lt_one hT
    (natDegree_associatedPoly_eq_two_mul hT hc) hroots
  rw [trigMahlerMeasure_derivative_eq hT, Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots,
    leadingCoeff_associatedPoly_T_one_mul_derivative hn hT hc,
    multiset_prod_max_one_norm_eq_one hroots', mul_one, norm_mul, Complex.norm_natCast, mul_comm]

/-- Equality case of Arestov's Mahler-measure bound when $0 < n$, $T \in \mathcal{T}_n^c$,
$T_n \neq 0$, and all roots of `associatedPoly n T` lie in $\overline{D}$. -/
theorem arestov_mahlerMeasure_eq_of_roots_mem_closedDisk {n : ℕ} (hn : 0 < n)
    {T : LaurentPolynomial ℂ} (hT : T ∈ trigPolySubmodule n) (hc : T.coeff (n : ℤ) ≠ 0)
    (hroots : ∀ w ∈ (associatedPoly n T).roots, w ∈ Metric.closedBall (0 : ℂ) 1) :
    trigMahlerMeasure (derivative T) = (n : ℝ) * trigMahlerMeasure T := by
  rw [trigMahlerMeasure_derivative_eq_of_roots_mem_closedDisk hn hT hc hroots,
    trigMahlerMeasure_eq_norm_coeff_of_roots_mem_closedDisk hT hc hroots]

/-! ### Blaschke reflection of exterior roots -/

/-- The Blaschke-reflected algebraic polynomial $R_{2n} \in \mathbb{C}[X]$ associated with
$T \in \mathcal{T}_n^c$, replacing each root $\zeta$ outside $\overline{D}$ with
$1 - \overline{\zeta} X$ while retaining $X - \zeta$ for roots in $\overline{D}$. -/
noncomputable def blaschkeReflectedPoly (n : ℕ) (T : LaurentPolynomial ℂ) : Polynomial ℂ :=
  Polynomial.C (T.coeff (n : ℤ)) *
    (((associatedPoly n T).roots.filter (fun ζ ↦ 1 < ‖ζ‖)).map
      (fun ζ ↦ 1 - Polynomial.C (star ζ) * Polynomial.X)).prod *
    (((associatedPoly n T).roots.filter (fun ζ ↦ ¬ 1 < ‖ζ‖)).map
      (fun ζ ↦ Polynomial.X - Polynomial.C ζ)).prod

/-- Definitional unfolding of `blaschkeReflectedPoly`. -/
theorem blaschkeReflectedPoly_def (n : ℕ) (T : LaurentPolynomial ℂ) :
    blaschkeReflectedPoly n T =
      Polynomial.C (T.coeff (n : ℤ)) *
        (((associatedPoly n T).roots.filter (fun ζ ↦ 1 < ‖ζ‖)).map
          (fun ζ ↦ 1 - Polynomial.C (star ζ) * Polynomial.X)).prod *
        (((associatedPoly n T).roots.filter (fun ζ ↦ ¬ 1 < ‖ζ‖)).map
          (fun ζ ↦ Polynomial.X - Polynomial.C ζ)).prod := by rfl

/-- The Blaschke-reflected trigonometric polynomial $V_n(z) = z^{-n} R_{2n}(z)$. -/
noncomputable def blaschkeReflectedTrigPoly (n : ℕ) (T : LaurentPolynomial ℂ) :
    LaurentPolynomial ℂ :=
  (blaschkeReflectedPoly n T).toLaurent * LaurentPolynomial.T (-(n : ℤ))

/-- Definitional unfolding of `blaschkeReflectedTrigPoly`. -/
theorem blaschkeReflectedTrigPoly_def (n : ℕ) (T : LaurentPolynomial ℂ) :
    blaschkeReflectedTrigPoly n T =
      (blaschkeReflectedPoly n T).toLaurent * LaurentPolynomial.T (-(n : ℤ)) := by rfl

/-- Applying `associatedPoly n` to `blaschkeReflectedTrigPoly n T` recovers
`blaschkeReflectedPoly n T`. -/
@[simp, grind =]
theorem associatedPoly_blaschkeReflectedTrigPoly (n : ℕ) (T : LaurentPolynomial ℂ) :
    associatedPoly n (blaschkeReflectedTrigPoly n T) = blaschkeReflectedPoly n T :=
  associatedPoly_toLaurent_mul_T_neg n (blaschkeReflectedPoly n T)

private lemma one_sub_C_mul_X_ne_zero (a : ℂ) :
    (1 - Polynomial.C a * Polynomial.X : Polynomial ℂ) ≠ 0 := fun h ↦
  (one_ne_zero (α := ℂ)) (by simpa using congrArg (Polynomial.eval 0) h)

private lemma natDegree_one_sub_C_mul_X {a : ℂ} (ha : a ≠ 0) :
    (1 - Polynomial.C a * Polynomial.X : Polynomial ℂ).natDegree = 1 := by
  have hdeg : (Polynomial.C a * Polynomial.X : Polynomial ℂ).natDegree = 1 := by
    rw [Polynomial.natDegree_C_mul ha, Polynomial.natDegree_X]
  rw [sub_eq_add_neg, add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> simp [hdeg]

private lemma prod_reflected_ne_zero_and_natDegree {M : Multiset ℂ} (hM : ∀ ζ ∈ M, 1 < ‖ζ‖) :
    (M.map (fun ζ ↦ (1 - Polynomial.C (star ζ) * Polynomial.X : Polynomial ℂ))).prod ≠ 0 ∧
      (M.map (fun ζ ↦ (1 - Polynomial.C (star ζ) * Polynomial.X : Polynomial ℂ))).prod.natDegree =
        M.card := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons ζ s ih =>
    have hζ0 : star ζ ≠ 0 := star_ne_zero.mpr
      (norm_ne_zero_iff.mp (lt_trans zero_lt_one (hM ζ (Multiset.mem_cons_self ζ s))).ne')
    obtain ⟨hs0, hsdeg⟩ := ih fun w hw ↦ hM w (Multiset.mem_cons_of_mem hw)
    have hf0 := one_sub_C_mul_X_ne_zero (star ζ)
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    exact ⟨mul_ne_zero hf0 hs0, by
      rw [Polynomial.natDegree_mul hf0 hs0, natDegree_one_sub_C_mul_X hζ0, hsdeg, add_comm]⟩

private lemma prod_X_sub_C_ne_zero (M : Multiset ℂ) :
    (M.map (fun ζ ↦ Polynomial.X - Polynomial.C ζ)).prod ≠ 0 := by
  rw [ne_eq, Multiset.prod_eq_zero_iff]; intro h0
  rcases Multiset.mem_map.mp h0 with ⟨ζ, _, h⟩; exact Polynomial.X_sub_C_ne_zero ζ h

private lemma norm_one_sub_star_mul_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) (ζ : ℂ) :
    ‖1 - star ζ * z‖ = ‖z - ζ‖ := by
  have hzz : z * star z = 1 := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow,
      Complex.ofReal_one]
  rw [show 1 - star ζ * z = z * star (z - ζ) by rw [star_sub, mul_sub, hzz, mul_comm (star ζ) z],
    norm_mul, hz, one_mul, norm_star]

/-- When $T \in \mathcal{T}_n^c$ has $T_n \neq 0$, `blaschkeReflectedPoly n T` is nonzero. -/
theorem blaschkeReflectedPoly_ne_zero {n : ℕ} {T : LaurentPolynomial ℂ}
    (hc : T.coeff (n : ℤ) ≠ 0) : blaschkeReflectedPoly n T ≠ 0 := by
  rw [blaschkeReflectedPoly_def]
  exact mul_ne_zero (mul_ne_zero (Polynomial.C_ne_zero.mpr hc)
    (prod_reflected_ne_zero_and_natDegree fun _ h ↦ (Multiset.mem_filter.mp h).2).1)
    (prod_X_sub_C_ne_zero _)

/-- When $T \in \mathcal{T}_n^c$ has $T_n \neq 0$, `blaschkeReflectedPoly n T` has degree $2n$. -/
theorem natDegree_blaschkeReflectedPoly {n : ℕ} {T : LaurentPolynomial ℂ}
    (hT : T ∈ trigPolySubmodule n) (hc : T.coeff (n : ℤ) ≠ 0) :
    (blaschkeReflectedPoly n T).natDegree = 2 * n := by
  have hC0 : (Polynomial.C (T.coeff (n : ℤ)) : Polynomial ℂ) ≠ 0 := Polynomial.C_ne_zero.mpr hc
  obtain ⟨hout0, hout_deg⟩ := prod_reflected_ne_zero_and_natDegree
    (M := (associatedPoly n T).roots.filter (fun ζ ↦ 1 < ‖ζ‖)) fun _ h ↦
      (Multiset.mem_filter.mp h).2
  have hin0 := prod_X_sub_C_ne_zero ((associatedPoly n T).roots.filter (fun ζ ↦ ¬ 1 < ‖ζ‖))
  have hin_deg := Polynomial.natDegree_multiset_prod_X_sub_C_eq_card
    ((associatedPoly n T).roots.filter (fun ζ ↦ ¬ 1 < ‖ζ‖))
  rw [blaschkeReflectedPoly_def, Polynomial.natDegree_mul (mul_ne_zero hC0 hout0) hin0,
    Polynomial.natDegree_mul hC0 hout0, Polynomial.natDegree_C, zero_add, hout_deg, hin_deg,
    ← Multiset.card_add, Multiset.filter_add_not, IsAlgClosed.card_roots_eq_natDegree]
  exact natDegree_associatedPoly_eq_two_mul hT hc

/-- When $T \in \mathcal{T}_n^c$ has $T_n \neq 0$, `blaschkeReflectedTrigPoly n T` belongs to
`trigPolySubmodule n`. -/
theorem blaschkeReflectedTrigPoly_mem_trigPolySubmodule {n : ℕ} {T : LaurentPolynomial ℂ}
    (hT : T ∈ trigPolySubmodule n) (hc : T.coeff (n : ℤ) ≠ 0) :
    blaschkeReflectedTrigPoly n T ∈ trigPolySubmodule n :=
  toLaurent_mul_T_neg_mem_trigPolySubmodule_of_natDegree_le
    (natDegree_blaschkeReflectedPoly hT hc).le

private lemma coeff_blaschkeReflectedTrigPoly_top_ne_zero {n : ℕ} {T : LaurentPolynomial ℂ}
    (hT : T ∈ trigPolySubmodule n) (hc : T.coeff (n : ℤ) ≠ 0) :
    (blaschkeReflectedTrigPoly n T).coeff (n : ℤ) ≠ 0 := by
  have hcoeff : (blaschkeReflectedTrigPoly n T).coeff (n : ℤ) =
      (blaschkeReflectedPoly n T).leadingCoeff := by
    rw [Polynomial.leadingCoeff, natDegree_blaschkeReflectedPoly hT hc,
      ← associatedPoly_blaschkeReflectedTrigPoly, coeff_associatedPoly]
    congr 1; omega
  exact hcoeff ▸ Polynomial.leadingCoeff_ne_zero.mpr (blaschkeReflectedPoly_ne_zero hc)

/-- When $T \in \mathcal{T}_n^c$ has $T_n \neq 0$, every root of `blaschkeReflectedPoly n T` lies
in $\overline{D}$. -/
theorem roots_blaschkeReflectedPoly_mem_closedDisk {n : ℕ} {T : LaurentPolynomial ℂ}
    (hc : T.coeff (n : ℤ) ≠ 0) :
    ∀ w ∈ (blaschkeReflectedPoly n T).roots, w ∈ Metric.closedBall (0 : ℂ) 1 := by
  intro w hw
  have hev : (blaschkeReflectedPoly n T).eval w = 0 :=
    (Polynomial.mem_roots (blaschkeReflectedPoly_ne_zero hc)).mp hw
  rw [blaschkeReflectedPoly_def, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_multiset_prod, Polynomial.eval_multiset_prod, Multiset.map_map,
    Multiset.map_map] at hev
  rcases mul_eq_zero.mp hev with hleft | hin
  · rcases Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp ((mul_eq_zero.mp hleft).resolve_left
      hc)) with ⟨ζ, hζ, hzero⟩
    dsimp only [Function.comp_apply] at hzero
    rw [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, sub_eq_zero] at hzero
    have hnorm : ‖ζ‖ * ‖w‖ = 1 := by simpa [norm_mul, norm_star] using (congrArg norm hzero).symm
    rw [Metric.mem_closedBall, dist_zero_right, eq_inv_of_mul_eq_one_right hnorm]
    exact inv_le_one_of_one_le₀ (Multiset.mem_filter.mp hζ).2.le
  · rcases Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hin) with ⟨ζ, hζ, hzero⟩
    dsimp only [Function.comp_apply] at hzero
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hzero
    simpa [Metric.mem_closedBall, dist_zero_right, hzero] using
      not_lt.mp (Multiset.mem_filter.mp hζ).2

/-- On $\partial D$, `blaschkeReflectedPoly n T` and `associatedPoly n T` have equal modulus. -/
theorem norm_eval_blaschkeReflectedPoly_of_mem_sphere {n : ℕ} {T : LaurentPolynomial ℂ}
    (hT : T ∈ trigPolySubmodule n) (hc : T.coeff (n : ℤ) ≠ 0) {z : ℂ}
    (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    ‖(blaschkeReflectedPoly n T).eval z‖ = ‖(associatedPoly n T).eval z‖ := by
  have hz1 : ‖z‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz
  have hP_eval : (associatedPoly n T).eval z =
      T.coeff (n : ℤ) * ((associatedPoly n T).roots.map (fun ζ ↦ z - ζ)).prod := by
    rw [(IsAlgClosed.splits (associatedPoly n T)).eval_eq_prod_roots z,
      leadingCoeff_associatedPoly_of_coeff_ne_zero hT hc]
  rw [hP_eval, ← Multiset.filter_add_not (fun ζ ↦ 1 < ‖ζ‖) (associatedPoly n T).roots,
    Multiset.map_add, Multiset.prod_add, ← mul_assoc, blaschkeReflectedPoly_def,
    Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
    Polynomial.eval_multiset_prod, norm_mul, norm_mul, norm_mul, norm_mul]
  congr 1
  · congr 1
    rw [Multiset.norm_prod, Multiset.norm_prod, Multiset.map_map, Multiset.map_map,
      Multiset.map_map]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun ζ _ ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, norm_one_sub_star_mul_of_norm_eq_one hz1 ζ]
  · rw [Multiset.map_map]
    exact congrArg Norm.norm (congrArg Multiset.prod (Multiset.map_congr rfl fun _ _ ↦ by simp))

/-- On $\partial D$, `blaschkeReflectedTrigPoly n T` and `T` have equal pointwise modulus. -/
theorem norm_evalComplex_blaschkeReflectedTrigPoly_of_mem_sphere {n : ℕ}
    {T : LaurentPolynomial ℂ} (hT : T ∈ trigPolySubmodule n) (hc : T.coeff (n : ℤ) ≠ 0) {z : ℂ}
    (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    ‖evalComplex (blaschkeReflectedTrigPoly n T) z‖ = ‖evalComplex T z‖ := by
  have hz1 : ‖z‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz
  rw [← norm_eval_associatedPoly_of_norm_eq_one
      (blaschkeReflectedTrigPoly_mem_trigPolySubmodule hT hc) hz1,
    associatedPoly_blaschkeReflectedTrigPoly,
    norm_eval_blaschkeReflectedPoly_of_mem_sphere hT hc hz,
    norm_eval_associatedPoly_of_norm_eq_one hT hz1]

/-- Exterior-root product formula for `trigMahlerMeasure T` when $T \in \mathcal{T}_n^c$ and
$T_n \neq 0$: $\|T\|_0 = |T_n| \prod_{|\zeta| > 1} |\zeta|$. -/
theorem trigMahlerMeasure_eq_norm_coeff_mul_prod_outside_roots {n : ℕ} {T : LaurentPolynomial ℂ}
    (hT : T ∈ trigPolySubmodule n) (hc : T.coeff (n : ℤ) ≠ 0) :
    trigMahlerMeasure T = ‖T.coeff (n : ℤ)‖ *
      (((associatedPoly n T).roots.filter (fun ζ ↦ 1 < ‖ζ‖)).map norm).prod := by
  rw [trigMahlerMeasure_eq_leadingCoeff_mul_prod_roots hT hc]; congr 1
  conv_lhs => rw [← Multiset.filter_add_not (fun ζ ↦ 1 < ‖ζ‖) (associatedPoly n T).roots]
  rw [Multiset.map_add, Multiset.prod_add]
  have hout :
      (((associatedPoly n T).roots.filter (fun ζ ↦ 1 < ‖ζ‖)).map (fun a ↦ max 1 ‖a‖)).prod =
        (((associatedPoly n T).roots.filter (fun ζ ↦ 1 < ‖ζ‖)).map norm).prod :=
    congrArg Multiset.prod (Multiset.map_congr rfl fun _ hζ ↦
      max_eq_right (Multiset.mem_filter.mp hζ).2.le)
  have hin :
      (((associatedPoly n T).roots.filter (fun ζ ↦ ¬ 1 < ‖ζ‖)).map (fun a ↦ max 1 ‖a‖)).prod =
        1 := Multiset.prod_eq_one fun x hx ↦ by
    rcases Multiset.mem_map.mp hx with ⟨ζ, hζ, rfl⟩
    exact max_eq_left (not_lt.mp (Multiset.mem_filter.mp hζ).2)
  rw [hout, hin, mul_one]

/-- Blaschke reflection preserves `trigMahlerMeasure` when $T \in \mathcal{T}_n^c$ and
$T_n \neq 0$. -/
theorem trigMahlerMeasure_blaschkeReflectedTrigPoly {n : ℕ} {T : LaurentPolynomial ℂ}
    (hT : T ∈ trigPolySubmodule n) (hc : T.coeff (n : ℤ) ≠ 0) :
    trigMahlerMeasure (blaschkeReflectedTrigPoly n T) = trigMahlerMeasure T :=
  le_antisymm
    (trigMahlerMeasure_mono_of_norm_le_on_sphere fun _ hz ↦
      (norm_evalComplex_blaschkeReflectedTrigPoly_of_mem_sphere hT hc hz).le)
    (trigMahlerMeasure_mono_of_norm_le_on_sphere fun _ hz ↦
      (norm_evalComplex_blaschkeReflectedTrigPoly_of_mem_sphere hT hc hz).symm.le)

/-- Top degree-$n$ Laurent coefficient norm of `blaschkeReflectedTrigPoly n T`. -/
theorem norm_coeff_blaschkeReflectedTrigPoly_top {n : ℕ} {T : LaurentPolynomial ℂ}
    (hT : T ∈ trigPolySubmodule n) (hc : T.coeff (n : ℤ) ≠ 0) :
    ‖(blaschkeReflectedTrigPoly n T).coeff (n : ℤ)‖ = ‖T.coeff (n : ℤ)‖ *
      (((associatedPoly n T).roots.filter (fun ζ ↦ 1 < ‖ζ‖)).map norm).prod := by
  rw [← trigMahlerMeasure_eq_norm_coeff_of_roots_mem_closedDisk
      (blaschkeReflectedTrigPoly_mem_trigPolySubmodule hT hc)
      (coeff_blaschkeReflectedTrigPoly_top_ne_zero hT hc)
      (by simpa using roots_blaschkeReflectedPoly_mem_closedDisk hc),
    trigMahlerMeasure_blaschkeReflectedTrigPoly hT hc,
    trigMahlerMeasure_eq_norm_coeff_mul_prod_outside_roots hT hc]

/-- Arestov's Mahler-measure inequality for $T \in \mathcal{T}_n^c$ with $0 < n$ and $T_n \neq 0$,
proved via Blaschke reflection and circle-derivative comparison. -/
theorem arestov_mahlerMeasure_of_coeff_ne_zero {n : ℕ} (hn : 0 < n) {T : LaurentPolynomial ℂ}
    (hT : T ∈ trigPolySubmodule n) (hc : T.coeff (n : ℤ) ≠ 0) :
    trigMahlerMeasure (derivative T) ≤ (n : ℝ) * trigMahlerMeasure T := by
  have hV := blaschkeReflectedTrigPoly_mem_trigPolySubmodule hT hc
  have hrootsV : ∀ w ∈ (associatedPoly n (blaschkeReflectedTrigPoly n T)).roots,
      w ∈ Metric.closedBall (0 : ℂ) 1 := by
    simpa using roots_blaschkeReflectedPoly_mem_closedDisk hc
  have hderiv_le := lemma2_2 hV hT (by simpa using natDegree_blaschkeReflectedPoly hT hc) hrootsV
    (fun _ hz ↦ (norm_evalComplex_blaschkeReflectedTrigPoly_of_mem_sphere hT hc hz).symm.le)
  calc
    trigMahlerMeasure (derivative T)
      ≤ trigMahlerMeasure (derivative (blaschkeReflectedTrigPoly n T)) :=
        trigMahlerMeasure_mono_of_norm_le_on_sphere hderiv_le
    _ = (n : ℝ) * trigMahlerMeasure (blaschkeReflectedTrigPoly n T) :=
        arestov_mahlerMeasure_eq_of_roots_mem_closedDisk hn hV
          (coeff_blaschkeReflectedTrigPoly_top_ne_zero hT hc) hrootsV
    _ = (n : ℝ) * trigMahlerMeasure T := by rw [trigMahlerMeasure_blaschkeReflectedTrigPoly hT hc]

/-! ### Arestov's $L^0$ Mahler-measure and logarithmic integral inequalities -/

/-- Arestov's Mahler-measure inequality: for every $n \in \mathbb{N}$ and $T \in \mathcal{T}_n^c$,
$\|T'\|_0 \le n \|T\|_0$. -/
theorem arestov_mahlerMeasure {n : ℕ} {T : LaurentPolynomial ℂ} (hT : T ∈ trigPolySubmodule n) :
    trigMahlerMeasure (derivative T) ≤ (n : ℝ) * trigMahlerMeasure T := by
  induction n with
  | zero =>
    rw [derivative_eq_zero_of_mem_zero hT, trigMahlerMeasure_zero, Nat.cast_zero, zero_mul]
  | succ m ih =>
    by_cases hpos : T.coeff ((m + 1 : ℕ) : ℤ) ≠ 0
    · exact arestov_mahlerMeasure_of_coeff_ne_zero (Nat.succ_pos m) hT hpos
    · rw [not_ne_iff] at hpos
      by_cases hneg : T.coeff (-((m + 1 : ℕ) : ℤ)) ≠ 0
      · have hinv_coeff : (LaurentPolynomial.invert T).coeff ((m + 1 : ℕ) : ℤ) ≠ 0 := by
          rwa [LaurentPolynomial.invert_apply]
        have hbound := arestov_mahlerMeasure_of_coeff_ne_zero (Nat.succ_pos m)
          (invert_mem_trigPolySubmodule hT) hinv_coeff
        rwa [trigMahlerMeasure_derivative_invert, trigMahlerMeasure_invert] at hbound
      · rw [not_ne_iff] at hneg
        exact (ih (mem_trigPolySubmodule_of_mem_succ_of_coeff_eq_zero hT hpos hneg)).trans
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ m))
            (trigMahlerMeasure_nonneg T))

private lemma evalComplex_inv_nat_smul (n : ℕ) (f : LaurentPolynomial ℂ) (z : ℂ) :
    evalComplex ((n : ℂ)⁻¹ • f) z = evalComplex f z / (n : ℂ) := by
  rw [evalComplex_smul, div_eq_mul_inv, mul_comm]

/-- Equivalence between $\|T'\|_0 \le n \|T\|_0$ and the logarithmic unit-circle average
inequality when $0 < n$ and `derivative T ≠ 0`. -/
theorem arestov_log_circleAverage_iff {n : ℕ} (hn : 0 < n) {T : LaurentPolynomial ℂ}
    (hd : derivative T ≠ 0) :
    trigMahlerMeasure (derivative T) ≤ (n : ℝ) * trigMahlerMeasure T ↔
      Real.circleAverage (fun z ↦ Real.log ‖evalComplex (derivative T) z / (n : ℂ)‖) 0 1 ≤
        Real.circleAverage (fun z ↦ Real.log ‖evalComplex T z‖) 0 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hT0 : T ≠ 0 := fun h0 ↦ hd (by simp [h0])
  have hd_smul_ne : (n : ℂ)⁻¹ • derivative T ≠ 0 :=
    smul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne')) hd
  have hscale : trigMahlerMeasure ((n : ℂ)⁻¹ • derivative T) =
      (n : ℝ)⁻¹ * trigMahlerMeasure (derivative T) := by
    rw [trigMahlerMeasure_smul, norm_inv, Complex.norm_natCast]
  have hfun : (fun z ↦ Real.log ‖evalComplex ((n : ℂ)⁻¹ • derivative T) z‖) =
      fun z ↦ Real.log ‖evalComplex (derivative T) z / (n : ℂ)‖ := by
    ext z; rw [evalComplex_inv_nat_smul]
  rw [← inv_mul_le_iff₀ hn_pos, ← hscale, trigMahlerMeasure_def_of_ne_zero hd_smul_ne,
    trigMahlerMeasure_def_of_ne_zero hT0, Real.exp_le_exp, trigLogMahlerMeasure_def,
    trigLogMahlerMeasure_def, hfun]

/-- Equivalence between $\|T'\|_0 \le n \|T\|_0$ and the logarithmic unit-circle integral
inequality when $0 < n$ and `derivative T ≠ 0`. -/
theorem arestov_log_integral_iff {n : ℕ} (hn : 0 < n) {T : LaurentPolynomial ℂ}
    (hd : derivative T ≠ 0) :
    trigMahlerMeasure (derivative T) ≤ (n : ℝ) * trigMahlerMeasure T ↔
      ∫ θ in 0..2 * π, Real.log ‖evalComplex (derivative T) (circleMap 0 1 θ) / (n : ℂ)‖ ≤
        ∫ θ in 0..2 * π, Real.log ‖evalComplex T (circleMap 0 1 θ)‖ := by
  rw [arestov_log_circleAverage_iff hn hd, Real.circleAverage_def, Real.circleAverage_def,
    smul_eq_mul, smul_eq_mul, mul_le_mul_iff_right₀ (inv_pos.mpr Real.two_pi_pos)]

/-- Logarithmic unit-circle average inequality for $0 < n$, $T \in \mathcal{T}_n^c$, and
`derivative T ≠ 0`. -/
theorem arestov_log_circleAverage {n : ℕ} (hn : 0 < n) {T : LaurentPolynomial ℂ}
    (hT : T ∈ trigPolySubmodule n) (hd : derivative T ≠ 0) :
    Real.circleAverage (fun z ↦ Real.log ‖evalComplex (derivative T) z / (n : ℂ)‖) 0 1 ≤
      Real.circleAverage (fun z ↦ Real.log ‖evalComplex T z‖) 0 1 :=
  (arestov_log_circleAverage_iff hn hd).mp (arestov_mahlerMeasure hT)

/-- Logarithmic unit-circle integral inequality for $0 < n$, $T \in \mathcal{T}_n^c$, and
`derivative T ≠ 0`. -/
theorem arestov_log_integral {n : ℕ} (hn : 0 < n) {T : LaurentPolynomial ℂ}
    (hT : T ∈ trigPolySubmodule n) (hd : derivative T ≠ 0) :
    ∫ θ in 0..2 * π, Real.log ‖evalComplex (derivative T) (circleMap 0 1 θ) / (n : ℂ)‖ ≤
      ∫ θ in 0..2 * π, Real.log ‖evalComplex T (circleMap 0 1 θ)‖ :=
  (arestov_log_integral_iff hn hd).mp (arestov_mahlerMeasure hT)

/-! ### Positive-part logarithmic ($\log^+$) unit-circle inequality -/

/-- Unit-circle average $\log^+$ inequality for $0 < n$ and $T \in \mathcal{T}_n^c$. -/
theorem arestov_posLog_circleAverage {n : ℕ} (hn : 0 < n) {T : LaurentPolynomial ℂ}
    (hT : T ∈ trigPolySubmodule n) :
    Real.circleAverage (fun z ↦ log⁺ ‖evalComplex (derivative T) z / (n : ℂ)‖) 0 1 ≤
      Real.circleAverage (fun z ↦ log⁺ ‖evalComplex T z‖) 0 1 := by
  have hnC_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let D_scaled : LaurentPolynomial ℂ := (n : ℂ)⁻¹ • derivative T
  have hD_fun : (fun z ↦ log⁺ ‖evalComplex (derivative T) z / (n : ℂ)‖) =
      fun z ↦ log⁺ ‖evalComplex D_scaled z‖ := by
    ext z; rw [show D_scaled = (n : ℂ)⁻¹ • derivative T from rfl, evalComplex_inv_nat_smul]
  rw [hD_fun, ← circleAverage_circleAverage_log_norm_add D_scaled ((n : ℤ) - 1),
    ← circleAverage_circleAverage_log_norm_add T (n : ℤ), Real.circleAverage_def,
    Real.circleAverage_def, smul_eq_mul, smul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr Real.two_pi_pos.le)
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
    intervalIntegral.integral_of_le Real.two_pi_pos.le]
  have hintL := (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp
    ((circleIntegrable_def _ 0 1).mp
      (circleIntegrable_circleAverage_log_norm_add D_scaled ((n : ℤ) - 1)))
  have hintR := (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp
    ((circleIntegrable_def _ 0 1).mp (circleIntegrable_circleAverage_log_norm_add T (n : ℤ)))
  refine MeasureTheory.integral_mono_ae hintL hintR ?_
  let w₀ : ℂ := -((derivative T).coeff ((n : ℤ) - 1) / (n : ℂ))
  let S : Set ℝ := {s ∈ Ioc 0 (2 * π) | circleMap 0 1 s = w₀}
  have hS_fin : S.Finite := by
    refine Set.Finite.of_finite_image (f := circleMap 0 1)
      ((Set.finite_singleton w₀).subset fun _ ⟨_, ⟨_, hsw⟩, hmap⟩ ↦ hmap ▸ hsw) ?_
    have hinj := injOn_circleMap_of_abs_sub_le (c := 0) one_ne_zero
      (by rw [zero_sub, abs_neg, abs_of_nonneg Real.two_pi_pos.le])
    rw [Set.uIoc_of_le Real.two_pi_pos.le] at hinj; exact hinj.mono fun _ hs ↦ hs.1
  have hS_ae : ∀ᵐ s ∂volume, s ∉ S :=
    ae_iff.mpr (by simpa [S, and_assoc] using hS_fin.measure_zero volume)
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hS_ae] with s hsIoc hsnS
  let w : ℂ := circleMap 0 1 s
  let Tw : LaurentPolynomial ℂ := T + C w * LaurentPolynomial.T (n : ℤ)
  have hTw_mem : Tw ∈ trigPolySubmodule n :=
    (trigPolySubmodule n).add_mem hT (C_mul_T_mem_trigPolySubmodule w (by simp))
  have hdTw_ne : derivative Tw ≠ 0 := by
    intro hd0
    have hcoeff := congrArg (fun p : LaurentPolynomial ℂ ↦ p.coeff ((n : ℤ) - 1)) hd0
    simp only [Tw, map_add, derivative_C_mul_T, Int.cast_natCast, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, coeff_C_mul, T_apply, ↓reduceIte, mul_one,
      AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hcoeff
    refine hsnS ⟨hsIoc, ?_⟩; change w = w₀
    rw [show w = (w * (n : ℂ)) / (n : ℂ) from (mul_div_cancel_right₀ w hnC_ne).symm,
      eq_neg_of_add_eq_zero_right hcoeff, neg_div]
  have hstep := arestov_log_circleAverage hn hTw_mem hdTw_ne
  have hLHS : (fun z ↦ Real.log ‖evalComplex (derivative Tw) z / (n : ℂ)‖) =
      fun z ↦ Real.log ‖evalComplex D_scaled z + w * z ^ ((n : ℤ) - 1)‖ := by
    ext z; simp only [Tw, D_scaled, map_add, derivative_C_mul_T, Int.cast_natCast,
      evalComplex_add, evalComplex_C_mul_T, evalComplex_inv_nat_smul]
    rw [add_div, mul_assoc, mul_comm (n : ℂ), ← mul_assoc, mul_div_cancel_right₀ _ hnC_ne]
  have hRHS : (fun z ↦ Real.log ‖evalComplex Tw z‖) =
      fun z ↦ Real.log ‖evalComplex T z + w * z ^ (n : ℤ)‖ := by ext z; simp [Tw]
  rwa [hLHS, hRHS] at hstep

/-- Unit-circle integral $\log^+$ inequality for $0 < n$ and $T \in \mathcal{T}_n^c$. -/
theorem arestov_posLog_integral {n : ℕ} (hn : 0 < n) {T : LaurentPolynomial ℂ}
    (hT : T ∈ trigPolySubmodule n) :
    ∫ θ in 0..2 * π, log⁺ ‖evalComplex (derivative T) (circleMap 0 1 θ) / (n : ℂ)‖ ≤
      ∫ θ in 0..2 * π, log⁺ ‖evalComplex T (circleMap 0 1 θ)‖ := by
  have h := arestov_posLog_circleAverage hn hT
  rwa [Real.circleAverage_def, Real.circleAverage_def, smul_eq_mul, smul_eq_mul,
    mul_le_mul_iff_right₀ (inv_pos.mpr Real.two_pi_pos)] at h

/-! ### Arestov's $L^p$ inequality for all $p > 0$ -/

/-- Unit-circle $p$-th moment inequality for $0 < p$ and $T \in \mathcal{T}_n^c$. -/
theorem arestov_rpow_circleAverage {n : ℕ} {p : ℝ} (hp : 0 < p) {T : LaurentPolynomial ℂ}
    (hT : T ∈ trigPolySubmodule n) :
    Real.circleAverage (fun z ↦ ‖evalComplex (derivative T) z‖ ^ p) 0 1 ≤
      (n : ℝ) ^ p * Real.circleAverage (fun z ↦ ‖evalComplex T z‖ ^ p) 0 1 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [derivative_eq_zero_of_mem_zero hT]; simp [Real.zero_rpow hp.ne', Real.circleAverage_const]
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    let D_scaled : LaurentPolynomial ℂ := (n : ℂ)⁻¹ • derivative T
    have hscaled : Real.circleAverage (fun z ↦ ‖evalComplex D_scaled z‖ ^ p) 0 1 ≤
        Real.circleAverage (fun z ↦ ‖evalComplex T z‖ ^ p) 0 1 := by
      rw [circleAverage_rpow_eq_integral_circleAverage_posLog hp D_scaled,
        circleAverage_rpow_eq_integral_circleAverage_posLog hp T]
      refine MeasureTheory.setIntegral_mono_on
        (integrableOn_circleAverage_posLog_mul_rpow hp D_scaled)
        (integrableOn_circleAverage_posLog_mul_rpow hp T) measurableSet_Ioi fun a ha ↦ ?_
      have ha0 : 0 < a := ha
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (sq_nonneg p) (Real.rpow_nonneg ha0.le _))
      have hpos := arestov_posLog_circleAverage hn ((trigPolySubmodule n).smul_mem (a : ℂ)⁻¹ hT)
      have hL : (fun z ↦ log⁺ ‖evalComplex (derivative ((a : ℂ)⁻¹ • T)) z / (n : ℂ)‖) =
          fun z ↦ log⁺ ‖evalComplex D_scaled z / (a : ℂ)‖ := by
        ext z; simp only [D_scaled, map_smul, evalComplex_smul]; congr 2
        rw [div_eq_mul_inv, div_eq_mul_inv]; ring
      have hR : (fun z ↦ log⁺ ‖evalComplex ((a : ℂ)⁻¹ • T) z‖) =
          fun z ↦ log⁺ ‖evalComplex T z / (a : ℂ)‖ := by
        ext z; rw [evalComplex_smul, div_eq_mul_inv, mul_comm]
      rwa [hL, hR] at hpos
    have hfun : (fun z : ℂ ↦ ‖evalComplex D_scaled z‖ ^ p) =
        fun z : ℂ ↦ (((n : ℝ) ^ p)⁻¹) • (‖evalComplex (derivative T) z‖ ^ p) := by
      ext z; simp only [D_scaled, evalComplex_smul, norm_mul, norm_inv, Complex.norm_natCast,
        smul_eq_mul]
      rw [Real.mul_rpow (inv_nonneg.mpr hn_pos.le) (norm_nonneg _), Real.inv_rpow hn_pos.le]
    rwa [hfun, Real.circleAverage_fun_smul, smul_eq_mul,
      inv_mul_le_iff₀ (Real.rpow_pos_of_pos hn_pos p)] at hscaled

/-- Unit-circle $p$-th power integral form of Arestov's inequality for $0 < p$ and
$T \in \mathcal{T}_n^c$. -/
theorem arestov_rpow_integral {n : ℕ} {p : ℝ} (hp : 0 < p) {T : LaurentPolynomial ℂ}
    (hT : T ∈ trigPolySubmodule n) :
    ∫ θ in 0..2 * π, ‖evalComplex (derivative T) (circleMap 0 1 θ)‖ ^ p ≤
      (n : ℝ) ^ p * ∫ θ in 0..2 * π, ‖evalComplex T (circleMap 0 1 θ)‖ ^ p := by
  have h := arestov_rpow_circleAverage hp hT
  rwa [Real.circleAverage_def, Real.circleAverage_def, smul_eq_mul, smul_eq_mul,
    mul_left_comm ((n : ℝ) ^ p), mul_le_mul_iff_right₀ (inv_pos.mpr Real.two_pi_pos)] at h

/-- Arestov's unit-circle $L^p$ inequality: for $p > 0$ and $T \in \mathcal{T}_n^c$,
$\|T'\|_p \le n \|T\|_p$. -/
theorem arestov_circleLpNorm {n : ℕ} {p : ℝ} (hp : 0 < p) {T : LaurentPolynomial ℂ}
    (hT : T ∈ trigPolySubmodule n) :
    trigCircleLpNorm p (derivative T) ≤ (n : ℝ) * trigCircleLpNorm p T := by
  have havg_nonneg : 0 ≤ Real.circleAverage (fun z ↦ ‖evalComplex (derivative T) z‖ ^ p) 0 1 :=
    Real.circleAverage_nonneg_of_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hT_avg_nonneg : 0 ≤ Real.circleAverage (fun z ↦ ‖evalComplex T z‖ ^ p) 0 1 :=
    Real.circleAverage_nonneg_of_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [trigCircleLpNorm_def, trigCircleLpNorm_def]
  exact (Real.rpow_le_rpow havg_nonneg (arestov_rpow_circleAverage hp hT)
    (inv_nonneg.mpr hp.le)).trans_eq <| by
      rw [Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg n) p) hT_avg_nonneg,
        Real.rpow_rpow_inv (Nat.cast_nonneg n) hp.ne']

/-! ### Bernstein's $L^\infty$ inequality and algebraic-polynomial specializations -/

private lemma associatedPoly_C_mul_T_top (n : ℕ) (c : ℂ) :
    associatedPoly n (C c * LaurentPolynomial.T (n : ℤ)) =
      Polynomial.C c * Polynomial.X ^ (2 * n) := by
  ext k
  rw [coeff_associatedPoly, coeff_C_mul, T_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  congr 1; split_ifs <;> first | rfl | omega

/-- Pointwise Bernstein bound on $\partial D$: for $T \in \mathcal{T}_n^c$ and $z \in \partial D$,
$|T'(z)| \le n \|T\|_\infty$. -/
theorem norm_evalComplex_derivative_le_mul_trigCircleSupNorm {n : ℕ} {T : LaurentPolynomial ℂ}
    (hT : T ∈ trigPolySubmodule n) {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    ‖evalComplex (derivative T) z‖ ≤ (n : ℝ) * trigCircleSupNorm T := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [derivative_eq_zero_of_mem_zero hT]; simp
  rcases eq_or_ne T 0 with rfl | hT0
  · simp
  let M : ℝ := trigCircleSupNorm T
  have hM_ne : M ≠ 0 := trigCircleSupNorm_eq_zero_iff.not.mpr hT0
  have hM_pos : 0 < M := lt_of_le_of_ne (trigCircleSupNorm_nonneg T) hM_ne.symm
  have hMC_ne : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM_pos.ne'
  let V : LaurentPolynomial ℂ := C (M : ℂ) * LaurentPolynomial.T (n : ℤ)
  have hV : V ∈ trigPolySubmodule n := C_mul_T_mem_trigPolySubmodule (M : ℂ) (by simp)
  have hdegV : (associatedPoly n V).natDegree = 2 * n :=
    natDegree_associatedPoly_eq_two_mul hV (by simp [V, coeff_C_mul, hMC_ne])
  have hrootsV : ∀ w ∈ (associatedPoly n V).roots, w ∈ Metric.closedBall (0 : ℂ) 1 := by
    intro w hw
    have hassoc := associatedPoly_C_mul_T_top n (M : ℂ)
    have hV0 : associatedPoly n V ≠ 0 := hassoc ▸ mul_ne_zero
      (Polynomial.C_ne_zero.mpr hMC_ne) (pow_ne_zero _ Polynomial.X_ne_zero)
    have hev : (associatedPoly n V).eval w = 0 := (Polynomial.mem_roots hV0).mp hw
    rw [hassoc, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X] at hev
    simp [eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hev).resolve_left hMC_ne)]
  have hsphere : ∀ ζ ∈ Metric.sphere (0 : ℂ) 1, ‖evalComplex T ζ‖ ≤ ‖evalComplex V ζ‖ :=
    fun _ hζ ↦ by simpa [V, mem_sphere_zero_iff_norm.mp hζ, abs_of_pos hM_pos] using
      norm_evalComplex_le_trigCircleSupNorm hζ
  have hle := lemma2_2 hV hT hdegV hrootsV hsphere z hz
  have hz1 : ‖z‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz
  have hdV : ‖evalComplex (derivative V) z‖ = (n : ℝ) * M := by
    simp only [V, derivative_C_mul_T, Int.cast_natCast, evalComplex_C_mul_T, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM_pos, Complex.norm_natCast, norm_zpow,
      hz1, one_zpow, mul_one]
    exact mul_comm M (n : ℝ)
  rwa [hdV] at hle

/-- Bernstein's unit-circle $L^\infty$ inequality: for $T \in \mathcal{T}_n^c$,
$\|T'\|_\infty \le n \|T\|_\infty$. -/
theorem bernstein_circleSupNorm {n : ℕ} {T : LaurentPolynomial ℂ} (hT : T ∈ trigPolySubmodule n) :
    trigCircleSupNorm (derivative T) ≤ (n : ℝ) * trigCircleSupNorm T :=
  trigCircleSupNorm_le_iff.mpr fun _ hz ↦
    norm_evalComplex_derivative_le_mul_trigCircleSupNorm hT hz

/-- Mahler's inequality for complex algebraic polynomials with `P.natDegree ≤ n`. -/
theorem mahler_inequality_polynomial_of_natDegree_le {n : ℕ} {P : Polynomial ℂ}
    (hP : P.natDegree ≤ n) : P.derivative.mahlerMeasure ≤ (n : ℝ) * P.mahlerMeasure := by
  rw [← trigMahlerMeasure_toLaurent P.derivative, ← trigMahlerMeasure_toLaurent P,
    ← derivative_toLaurent]
  exact arestov_mahlerMeasure (toLaurent_mem_trigPolySubmodule_of_natDegree_le hP)

/-- Mahler's inequality for complex algebraic polynomials $P \in \mathcal{P}_n^c$. -/
theorem mahler_inequality_polynomial {n : ℕ} {P : Polynomial ℂ}
    (hP : P ∈ Polynomial.degreeLE ℂ n) :
    P.derivative.mahlerMeasure ≤ (n : ℝ) * P.mahlerMeasure :=
  mahler_inequality_polynomial_of_natDegree_le
    (Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hP))

/-- Arestov's $L^p$ inequality for algebraic polynomials with `P.natDegree ≤ n` ($p > 0$). -/
theorem arestov_circleLpNorm_polynomial_of_natDegree_le {n : ℕ} {p : ℝ} (hp : 0 < p)
    {P : Polynomial ℂ} (hP : P.natDegree ≤ n) :
    polyCircleLpNorm p P.derivative ≤ (n : ℝ) * polyCircleLpNorm p P := by
  rw [← trigCircleLpNorm_toLaurent p P.derivative, ← trigCircleLpNorm_toLaurent p P,
    ← derivative_toLaurent]
  exact arestov_circleLpNorm hp (toLaurent_mem_trigPolySubmodule_of_natDegree_le hP)

/-- Arestov's $L^p$ inequality for algebraic polynomials $P \in \mathcal{P}_n^c$ ($p > 0$). -/
theorem arestov_circleLpNorm_polynomial {n : ℕ} {p : ℝ} (hp : 0 < p) {P : Polynomial ℂ}
    (hP : P ∈ Polynomial.degreeLE ℂ n) :
    polyCircleLpNorm p P.derivative ≤ (n : ℝ) * polyCircleLpNorm p P :=
  arestov_circleLpNorm_polynomial_of_natDegree_le hp
    (Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hP))

/-- Bernstein's $L^\infty$ inequality for complex algebraic polynomials with `P.natDegree ≤ n`. -/
theorem bernstein_circleSupNorm_polynomial_of_natDegree_le {n : ℕ} {P : Polynomial ℂ}
    (hP : P.natDegree ≤ n) : polyCircleSupNorm P.derivative ≤ (n : ℝ) * polyCircleSupNorm P := by
  rw [← trigCircleSupNorm_toLaurent P.derivative, ← trigCircleSupNorm_toLaurent P,
    ← derivative_toLaurent]
  exact bernstein_circleSupNorm (toLaurent_mem_trigPolySubmodule_of_natDegree_le hP)

/-- Bernstein's $L^\infty$ inequality for algebraic polynomials $P \in \mathcal{P}_n^c$. -/
theorem bernstein_circleSupNorm_polynomial {n : ℕ} {P : Polynomial ℂ}
    (hP : P ∈ Polynomial.degreeLE ℂ n) :
    polyCircleSupNorm P.derivative ≤ (n : ℝ) * polyCircleSupNorm P :=
  bernstein_circleSupNorm_polynomial_of_natDegree_le
    (Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hP))

/-! ### Sharpness on pure harmonics and two-sided trigonometric non-vacuity -/

private lemma integral_posLog_C_mul_T {c : ℂ} (hc : 1 < ‖c‖) (k : ℤ) :
    (∫ θ in 0..2 * π, log⁺ ‖evalComplex (C c * LaurentPolynomial.T k) (circleMap 0 1 θ)‖) =
      2 * π * Real.log ‖c‖ := by
  have hconst : ∀ θ : ℝ,
      log⁺ ‖evalComplex (C c * LaurentPolynomial.T k) (circleMap 0 1 θ)‖ = Real.log ‖c‖ :=
    fun θ ↦ by
      simp only [evalComplex_C_mul_T, norm_mul, norm_zpow, norm_circleMap_zero, abs_one,
        one_zpow, mul_one]
      exact Real.posLog_eq_log (by rw [abs_of_nonneg (norm_nonneg c)]; exact hc.le)
  simp only [hconst, intervalIntegral.integral_const, sub_zero, smul_eq_mul]

/-- Sharpness of the Mahler-measure, $\log^+$, $L^p$, and $L^\infty$ derivative bounds on every
top-degree harmonic $c T^n$ ($0 < n$, $c \in \mathbb{C}$), with strictly positive $\log^+$ value
$2\pi \log \|c\|$ when $\|c\| > 1$. -/
theorem sharpness_C_mul_T_top {n : ℕ} (hn : 0 < n) (c : ℂ) :
    C c * LaurentPolynomial.T (n : ℤ) ∈ trigPolySubmodule n ∧
      trigMahlerMeasure (derivative (C c * LaurentPolynomial.T (n : ℤ))) =
        (n : ℝ) * trigMahlerMeasure (C c * LaurentPolynomial.T (n : ℤ)) ∧
      (∀ p : ℝ, 0 < p → trigCircleLpNorm p (derivative (C c * LaurentPolynomial.T (n : ℤ))) =
        (n : ℝ) * trigCircleLpNorm p (C c * LaurentPolynomial.T (n : ℤ))) ∧
      trigCircleSupNorm (derivative (C c * LaurentPolynomial.T (n : ℤ))) =
        (n : ℝ) * trigCircleSupNorm (C c * LaurentPolynomial.T (n : ℤ)) ∧
      (1 < ‖c‖ →
        ∫ θ in 0..2 * π, log⁺ ‖evalComplex (derivative (C c * LaurentPolynomial.T (n : ℤ)))
            (circleMap 0 1 θ) / (n : ℂ)‖ =
          ∫ θ in 0..2 * π, log⁺ ‖evalComplex (C c * LaurentPolynomial.T (n : ℤ))
            (circleMap 0 1 θ)‖ ∧
        ∫ θ in 0..2 * π, log⁺ ‖evalComplex (C c * LaurentPolynomial.T (n : ℤ))
            (circleMap 0 1 θ)‖ = 2 * π * Real.log ‖c‖ ∧ 0 < 2 * π * Real.log ‖c‖) := by
  have hT_lp : ∀ p : ℝ, 0 < p → ∀ k : ℤ,
      trigCircleLpNorm p (LaurentPolynomial.T k : LaurentPolynomial ℂ) = 1 := fun p _ k ↦ by
    rw [trigCircleLpNorm_def, Real.circleAverage_const_on_circle (a := 1)]
    · exact Real.one_rpow p⁻¹
    · intro z hz; rw [abs_one, mem_sphere_zero_iff_norm] at hz; simp [hz]
  have hsup_C_mul_T : ∀ a : ℂ, ∀ k : ℤ,
      trigCircleSupNorm (C a * LaurentPolynomial.T k) = ‖a‖ := fun a k ↦ by
    refine le_antisymm (trigCircleSupNorm_le_iff.mpr fun z hz ↦ ?_) ?_
    · rw [mem_sphere_zero_iff_norm] at hz; simp [hz]
    · have hle := norm_evalComplex_le_trigCircleSupNorm
        (f := C a * LaurentPolynomial.T k) (z := 1) (by simp)
      rwa [evalComplex_C_mul_T, one_zpow, mul_one] at hle
  refine ⟨C_mul_T_mem_trigPolySubmodule c (by simp), ?_, ?_, ?_, ?_⟩
  · rw [derivative_C_mul_T, Int.cast_natCast, trigMahlerMeasure_C_mul, trigMahlerMeasure_T,
      mul_one, trigMahlerMeasure_C_mul, trigMahlerMeasure_T, mul_one, norm_mul,
      Complex.norm_natCast, mul_comm]
  · intro p hp
    rw [derivative_C_mul_T, Int.cast_natCast, trigCircleLpNorm_C_mul hp, hT_lp p hp, mul_one,
      trigCircleLpNorm_C_mul hp, hT_lp p hp, mul_one, norm_mul, Complex.norm_natCast, mul_comm]
  · rw [derivative_C_mul_T, Int.cast_natCast, hsup_C_mul_T, hsup_C_mul_T, norm_mul,
      Complex.norm_natCast, mul_comm]
  · intro hc1
    have hnC_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hL_congr : (fun θ ↦ log⁺ ‖evalComplex (derivative (C c * LaurentPolynomial.T (n : ℤ)))
          (circleMap 0 1 θ) / (n : ℂ)‖) =
        fun θ ↦ log⁺ ‖evalComplex (C c * LaurentPolynomial.T ((n : ℤ) - 1))
          (circleMap 0 1 θ)‖ := by
      ext θ; simp only [derivative_C_mul_T, Int.cast_natCast, evalComplex_C_mul_T]
      rw [mul_assoc, mul_comm (n : ℂ), ← mul_assoc, mul_div_cancel_right₀ _ hnC_ne]
    rw [hL_congr, integral_posLog_C_mul_T hc1, integral_posLog_C_mul_T hc1]
    exact ⟨rfl, rfl, mul_pos Real.two_pi_pos (Real.log_pos hc1)⟩

/-- Non-degenerate two-sided trigonometric polynomial family
$W_n(z) = z^{-n}(z - \frac{1}{2})^n(z - 2)^n \in \mathcal{T}_n^c$ for every $0 < n$ (in particular
for $n \ge 2$), having both bottom ($-n$) and top ($n$) Laurent modes nonzero, root $1/2$ strictly
inside $D$, and root $2$ strictly outside $\overline{D}$. -/
theorem twoSided_blaschke_witness {n : ℕ} (hn : 0 < n) :
    ∃ W : LaurentPolynomial ℂ,
      W ∈ trigPolySubmodule n ∧ W.coeff (-(n : ℤ)) ≠ 0 ∧ W.coeff (n : ℤ) ≠ 0 ∧ derivative W ≠ 0 ∧
      (1 / 2 : ℂ) ∈ (associatedPoly n W).roots ∧ (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 ∧
      (2 : ℂ) ∈ (associatedPoly n W).roots ∧ (2 : ℂ) ∉ Metric.closedBall (0 : ℂ) 1 ∧
      blaschkeReflectedTrigPoly n W ∈ trigPolySubmodule n ∧
      (∀ w ∈ (associatedPoly n (blaschkeReflectedTrigPoly n W)).roots,
        w ∈ Metric.closedBall (0 : ℂ) 1) ∧
      (∀ z ∈ Metric.sphere (0 : ℂ) 1,
        ‖evalComplex W z‖ = ‖evalComplex (blaschkeReflectedTrigPoly n W) z‖) ∧
      trigMahlerMeasure W = (2 : ℝ) ^ n ∧ trigMahlerMeasure (derivative W) ≤
        (n : ℝ) * trigMahlerMeasure W ∧
      (∀ p : ℝ, 0 < p → trigCircleLpNorm p (derivative W) ≤ (n : ℝ) * trigCircleLpNorm p W) := by
  classical
  let Q : Polynomial ℂ :=
    (Polynomial.X - Polynomial.C (1 / 2 : ℂ)) * (Polynomial.X - Polynomial.C 2)
  let P : Polynomial ℂ := Q ^ n
  let W : LaurentPolynomial ℂ := P.toLaurent * LaurentPolynomial.T (-(n : ℤ))
  have hQ_monic : Q.Monic :=
    (Polynomial.monic_X_sub_C _).mul (Polynomial.monic_X_sub_C _)
  have hP_monic : P.Monic := hQ_monic.pow n
  have hQ_deg : Q.natDegree = 2 := by
    dsimp [Q]
    rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _),
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
  have hP_deg : P.natDegree = 2 * n := by
    dsimp [P]; rw [hQ_monic.natDegree_pow, hQ_deg, mul_comm]
  have hW_mem : W ∈ trigPolySubmodule n :=
    toLaurent_mul_T_neg_mem_trigPolySubmodule_of_natDegree_le hP_deg.le
  have hassoc : associatedPoly n W = P := associatedPoly_toLaurent_mul_T_neg n P
  have hQ_coeff0 : Q.coeff 0 = 1 := by
    dsimp [Q]
    simp only [Polynomial.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_sub]
    norm_num
  have hP_coeff0 : P.coeff 0 = 1 := by
    dsimp [P]; rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
      ← Polynomial.coeff_zero_eq_eval_zero, hQ_coeff0, one_pow]
  have hc_neg : W.coeff (-(n : ℤ)) = 1 := by
    have h := coeff_associatedPoly n W 0; rw [hassoc, hP_coeff0] at h; simpa using h.symm
  have hc_pos : W.coeff (n : ℤ) = 1 := by
    have h := coeff_associatedPoly n W (2 * n)
    have hsub : ((2 * n : ℕ) : ℤ) - (n : ℤ) = (n : ℤ) := by omega
    rw [hassoc, hsub] at h
    rw [← h, ← hP_deg]
    exact hP_monic.leadingCoeff
  have hcn_ne : W.coeff (n : ℤ) ≠ 0 := hc_pos ▸ one_ne_zero
  have hQ_roots : Q.roots = {(1 / 2 : ℂ), (2 : ℂ)} := by
    dsimp [Q]; rw [Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (Polynomial.X_sub_C_ne_zero _)), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]; rfl
  have hroots_eq : (associatedPoly n W).roots = n • ({(1 / 2 : ℂ), (2 : ℂ)} : Multiset ℂ) := by
    rw [hassoc, show P = Q ^ n from rfl, Polynomial.roots_pow, hQ_roots]
  have hhalf_norm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have htwo_norm : ‖(2 : ℂ)‖ = 2 := by norm_num
  have hMW : trigMahlerMeasure W = (2 : ℝ) ^ n := by
    have hnot : ¬ (1 : ℝ) < 2⁻¹ := by norm_num
    have hgt : (1 : ℝ) < 2 := by norm_num
    rw [trigMahlerMeasure_eq_norm_coeff_mul_prod_outside_roots hW_mem hcn_ne, hc_pos, norm_one,
      one_mul, hroots_eq, Multiset.filter_nsmul, Multiset.insert_eq_cons, Multiset.filter_cons,
      Multiset.filter_singleton, hhalf_norm, htwo_norm]
    simp [hnot, hgt, Multiset.map_nsmul, Multiset.prod_nsmul]
  refine ⟨W, hW_mem, hc_neg ▸ one_ne_zero, hcn_ne,
    derivative_ne_zero_of_coeff_top_ne_zero hn hcn_ne,
    by rw [hroots_eq]; exact Multiset.mem_nsmul.mpr ⟨hn.ne', by simp⟩,
    by rw [Metric.mem_ball, dist_zero_right, hhalf_norm]; norm_num,
    by rw [hroots_eq]; exact Multiset.mem_nsmul.mpr ⟨hn.ne', by simp⟩,
    by rw [Metric.mem_closedBall, dist_zero_right, htwo_norm]; norm_num,
    blaschkeReflectedTrigPoly_mem_trigPolySubmodule hW_mem hcn_ne,
    by rw [associatedPoly_blaschkeReflectedTrigPoly]
       exact roots_blaschkeReflectedPoly_mem_closedDisk hcn_ne,
    fun z hz ↦ (norm_evalComplex_blaschkeReflectedTrigPoly_of_mem_sphere hW_mem hcn_ne hz).symm,
    hMW, arestov_mahlerMeasure hW_mem, fun p hp ↦ arestov_circleLpNorm hp hW_mem⟩

end Papers.arxiv_1904_11887

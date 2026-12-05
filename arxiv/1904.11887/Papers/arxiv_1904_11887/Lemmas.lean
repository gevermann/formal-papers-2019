module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Erdélyi, "Arestov's theorems on
   Bernstein's inequality", arXiv:1904.11887v1, https://arxiv.org/abs/1904.11887. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.Polynomial.Roots
public import Papers.arxiv_1904_11887.Basic

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.Analysis.Complex.Conformal.Rouche
import TauCeti.Analysis.Polynomial.Order

/-!
# Root-Location and Derivative Comparison Lemmas for Complex Trigonometric Polynomials

This module formalizes the two core complex-analytic auxiliary results on complex trigonometric
polynomials $\mathcal{T}_n^c$ from Section 2 of Tamás Erdélyi, *Arestov's theorems on
Bernstein's inequality* (`arXiv:1904.11887v1`), proved completely under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1904_11887.re_one_div_one_sub_gt_half`: for $\|\zeta\| < 1$,
  $\mathrm{Re}(1 / (1 - \zeta)) > 1/2$.
- `Papers.arxiv_1904_11887.mul_evalComplex_derivative_div_evalComplex`: logarithmic derivative
  formula $a S'(a) / S(a) = \sum_{j=1}^{2n} 1 / (1 - z_j / a) - n$ relating the derivative of
  $S \in \mathcal{T}_n^c$ to the roots of its associated polynomial $P_{2n}(z) = z^n S(z)$.
- `Papers.arxiv_1904_11887.lemma2_1_ball` and `Papers.arxiv_1904_11887.lemma2_1_closedBall`
  (with unit-disk specializations `lemma2_1_openDisk` and `lemma2_1_closedDisk`): when $n > 0$
  and $P_{2n}$ has all $2n$ zeros in an open or closed disk centered at $0$, all zeros of
  $S'$ lie in the same disk.
- `Papers.arxiv_1904_11887.norm_eval_le_of_sphere_le`: if $R \in \mathbb{C}[X]$ has all zeros
  in $\overline{D}$, $\deg P \le \deg R$, and $|P(z)| \le |R(z)|$ on $\partial D$, then
  $|P(z)| \le |R(z)|$ for all $|z| \ge 1$.
- `Papers.arxiv_1904_11887.lemma2_2`: if $V, T \in \mathcal{T}_n^c$, the associated polynomial
  of $V$ has all $2n$ zeros in $\overline{D}$, and $|T(z)| \le |V(z)|$ on $\partial D$, then
  $|T'(z)| \le |V'(z)|$ on $\partial D$.

## Source correspondence

Corresponds to Section 2 of `main.tex` (`lines 113–164`; Lemma 2.1
makes explicit the paper's standing positive-degree index bound $0 < n$):
- Root-location lemma (`lines 117–137`):
  `Papers.arxiv_1904_11887.re_one_div_one_sub_gt_half`,
  `Papers.arxiv_1904_11887.mul_evalComplex_derivative_div_evalComplex`,
  `Papers.arxiv_1904_11887.lemma2_1_ball`,
  `Papers.arxiv_1904_11887.lemma2_1_closedBall`,
  `Papers.arxiv_1904_11887.lemma2_1_openDisk`,
  `Papers.arxiv_1904_11887.lemma2_1_closedDisk`,
  `Papers.arxiv_1904_11887.roots_associatedPoly_T_one_mul_derivative_mem_ball`,
  `Papers.arxiv_1904_11887.roots_associatedPoly_T_one_mul_derivative_mem_closedBall`
- Circle-comparison derivative bound (`lines 139–164`):
  `Papers.arxiv_1904_11887.norm_eval_le_of_sphere_le`,
  `Papers.arxiv_1904_11887.lemma2_2`
-/

public section

namespace Papers.arxiv_1904_11887

open Complex LaurentPolynomial Metric
open scoped Polynomial LaurentPolynomial

private lemma analyticOrderNatAt_eval_poly {p : ℂ[X]} (hp : p ≠ 0) (a : ℂ) :
    analyticOrderNatAt (fun z ↦ p.eval z) a = p.rootMultiplicity a := by
  rw [analyticOrderNatAt, Polynomial.analyticOrderAt_eval hp a]; rfl

private lemma finsum_analyticOrderNatAt_eval_ball_poly {p : ℂ[X]} (hp : p ≠ 0) (c : ℂ) (r : ℝ) :
    (∑ᶠ z ∈ Metric.ball c r, analyticOrderNatAt (fun w ↦ p.eval w) z) =
      (p.roots.filter fun z ↦ dist z c < r).card := by
  set m := p.roots.filter fun z ↦ dist z c < r
  classical
  have hsub : (m.toFinset : Set ℂ) ⊆ Metric.ball c r := fun z hz ↦
    Metric.mem_ball.mpr (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hz)).2
  have hsupp : ∀ z ∈ Metric.ball c r ∩
      Function.support (fun z ↦ analyticOrderNatAt (fun w ↦ p.eval w) z), z ∈ m.toFinset := by
    rintro z ⟨hzb, hzs⟩
    rw [Function.mem_support, analyticOrderNatAt_eval_poly hp z, ← Polynomial.count_roots,
      ne_eq, Multiset.count_eq_zero, not_not] at hzs
    exact Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨hzs, Metric.mem_ball.mp hzb⟩)
  rw [finsum_mem_eq_sum_of_subset _ hsupp hsub, ← Multiset.toFinset_sum_count_eq m]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hzf : dist z c < r := (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hz)).2
  rw [analyticOrderNatAt_eval_poly hp z, ← Polynomial.count_roots]
  exact (Multiset.count_filter_of_pos (p := fun w ↦ dist w c < r) hzf).symm

/-! ### Root location for derivatives of trigonometric polynomials -/

/-- For every $\zeta \in \mathbb{C}$ with $\|\zeta\| < 1$, the real part of $(1 - \zeta)^{-1}$
strictly exceeds $1/2$. -/
theorem re_one_div_one_sub_gt_half {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    (1 : ℝ) / 2 < (1 / (1 - ζ)).re := by
  have hne : 1 - ζ ≠ 0 := by
    intro h
    have h1 : ζ = 1 := (sub_eq_zero.mp h).symm
    rw [h1, norm_one] at hζ
    exact lt_irrefl (1 : ℝ) hζ
  have hns_pos : 0 < Complex.normSq (1 - ζ) := Complex.normSq_pos.mpr hne
  have hζ_sq : ζ.re ^ 2 + ζ.im ^ 2 < 1 := by
    have hsq : ‖ζ‖ ^ 2 < 1 := by nlinarith [norm_nonneg ζ]
    rwa [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq] at hsq
  have hdiff : 0 < 2 * (1 - ζ).re - Complex.normSq (1 - ζ) := by
    rw [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
      zero_sub]
    nlinarith
  rw [one_div (1 - ζ), Complex.inv_re, lt_div_iff₀ hns_pos]
  linarith

private lemma multiset_sum_re (m : Multiset ℂ) :
    m.sum.re = (m.map Complex.re).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons x s ih => simp [ih]

private lemma multiset_mul_sum (a : ℂ) (m : Multiset ℂ) :
    a * m.sum = (m.map fun x ↦ a * x).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons x s ih => simp [mul_add, ih]

private lemma multiset_card_mul_lt_sum {m : Multiset ℝ} (hm : m ≠ 0) {c : ℝ}
    (hc : ∀ x ∈ m, c < x) :
    (m.card : ℝ) * c < m.sum := by
  induction m using Multiset.induction_on with
  | empty => contradiction
  | cons x s ih =>
    rcases eq_or_ne s 0 with rfl | hs
    · have hcx := hc x (Multiset.mem_singleton_self x)
      simpa using hcx
    · have hcx := hc x (Multiset.mem_cons_self x s)
      have hcs := ih hs fun y hy ↦ hc y (Multiset.mem_cons_of_mem hy)
      rw [Multiset.card_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, Multiset.sum_cons]
      linarith

/-- Logarithmic derivative identity expressing $a S'(a) / S(a)$ for $S \in \mathcal{T}_n^c$ in
terms of the roots of the associated algebraic polynomial `associatedPoly n S`. -/
theorem mul_evalComplex_derivative_div_evalComplex {n : ℕ} {S : LaurentPolynomial ℂ}
    (hS : S ∈ trigPolySubmodule n) {a : ℂ} (ha : a ≠ 0)
    (hPa : (associatedPoly n S).eval a ≠ 0) :
    a * evalComplex (derivative S) a / evalComplex S a =
      ((associatedPoly n S).roots.map fun z ↦ 1 / (1 - z / a)).sum - (n : ℂ) := by
  let P := associatedPoly n S
  have hS_eq : P.eval a = a ^ n * evalComplex S a := eval_associatedPoly hS ha
  have hSa : evalComplex S a ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hS_eq
    exact hPa hS_eq
  have hderiv := eval_derivative_associatedPoly hS ha
  have hdiv_lhs :
      a * P.derivative.eval a / P.eval a - (n : ℂ) =
        a * evalComplex (derivative S) a / evalComplex S a := by
    have han : a ^ n ≠ 0 := pow_ne_zero n ha
    calc
      a * P.derivative.eval a / P.eval a - (n : ℂ)
        = (a * P.derivative.eval a - (n : ℂ) * P.eval a) / P.eval a := by
            rw [sub_div, mul_div_cancel_right₀ _ hPa]
      _ = (a ^ (n + 1) * evalComplex (derivative S) a) / (a ^ n * evalComplex S a) := by
            rw [hderiv, hS_eq]
      _ = a * evalComplex (derivative S) a / evalComplex S a := by
            rw [pow_succ]
            field_simp [han, hSa]
  have hsplits := (IsAlgClosed.splits P).eval_derivative_div_eval_of_ne_zero hPa
  have hmul :
      a * (P.derivative.eval a / P.eval a) =
        (P.roots.map fun z ↦ 1 / (1 - z / a)).sum := by
    rw [hsplits, multiset_mul_sum, Multiset.map_map]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun z _ ↦ ?_)
    dsimp only [Function.comp_apply]
    by_cases hza : a = z
    · subst hza
      simp [div_self ha]
    · have hsub : a - z ≠ 0 := sub_ne_zero.mpr hza
      have hsub' : 1 - z / a ≠ 0 := by
        intro h0
        apply hsub
        have hz : z / a = 1 := (sub_eq_zero.mp h0).symm
        exact sub_eq_zero.mpr ((div_eq_one_iff_eq ha).mp hz).symm
      field_simp [ha, hsub, hsub']
  rw [← hdiv_lhs, mul_div_assoc, hmul]

/-- If $0 < n$, $0 < R$, $S \in \mathcal{T}_n^c$, and the associated polynomial
`associatedPoly n S` has degree $2n$ with all roots in `Metric.ball 0 R`, then
`derivative S` has no zeros outside `Metric.ball 0 R`. -/
theorem lemma2_1_ball {n : ℕ} (hn : 0 < n) {R : ℝ} (hR : 0 < R) {S : LaurentPolynomial ℂ}
    (hS : S ∈ trigPolySubmodule n) (hdeg : (associatedPoly n S).natDegree = 2 * n)
    (hroots : ∀ w ∈ (associatedPoly n S).roots, w ∈ Metric.ball (0 : ℂ) R) :
    ∀ a : ℂ, a ∉ Metric.ball (0 : ℂ) R → evalComplex (derivative S) a ≠ 0 := by
  intro a ha_out
  let P := associatedPoly n S
  have hP0 : P ≠ 0 := by
    intro h0
    have hd : (associatedPoly n S).natDegree = 0 := by simp [P, h0]
    omega
  have ha_norm : R ≤ ‖a‖ := by
    simpa [Metric.mem_ball, dist_zero_right, not_lt] using ha_out
  have ha0 : a ≠ 0 := norm_ne_zero_iff.mp (lt_of_lt_of_le hR ha_norm).ne'
  have hPa : P.eval a ≠ 0 := by
    intro h0
    have hmem : a ∈ P.roots := (Polynomial.mem_roots hP0).mpr h0
    exact ha_out (hroots a hmem)
  have hlog := mul_evalComplex_derivative_div_evalComplex hS ha0 hPa
  have hre_gt : (0 : ℝ) < (a * evalComplex (derivative S) a / evalComplex S a).re := by
    rw [hlog, Complex.sub_re, Complex.natCast_re, multiset_sum_re]
    set M := P.roots.map fun z ↦ (1 / (1 - z / a)).re
    have hM_eq : (Multiset.map Complex.re (P.roots.map fun z ↦ 1 / (1 - z / a))) = M := by
      rw [Multiset.map_map]
      rfl
    rw [hM_eq]
    have hcard : M.card = 2 * n := by
      change (P.roots.map fun z ↦ (1 / (1 - z / a)).re).card = 2 * n
      rw [Multiset.card_map, IsAlgClosed.card_roots_eq_natDegree]
      exact hdeg
    have hne : M ≠ 0 := by
      intro h0
      rw [h0, Multiset.card_zero] at hcard
      omega
    have hmem_gt : ∀ x ∈ M, (1 : ℝ) / 2 < x := by
      intro x hx
      rcases Multiset.mem_map.mp hx with ⟨z, hz, rfl⟩
      have hzR : ‖z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hroots z hz
      have hza : ‖z / a‖ < 1 := by
        rw [norm_div, div_lt_one (lt_of_lt_of_le hR ha_norm)]
        exact lt_of_lt_of_le hzR ha_norm
      exact re_one_div_one_sub_gt_half hza
    have hsum_gt : (M.card : ℝ) * ((1 : ℝ) / 2) < M.sum := multiset_card_mul_lt_sum hne hmem_gt
    have hmul_eq : (M.card : ℝ) * ((1 : ℝ) / 2) = (n : ℝ) := by
      rw [hcard]
      push_cast
      ring
    linarith
  intro hd0
  rw [hd0, mul_zero, zero_div, Complex.zero_re] at hre_gt
  exact lt_irrefl (0 : ℝ) hre_gt

/-- If $0 < n$, $0 < R$, $S \in \mathcal{T}_n^c$, and the associated polynomial
`associatedPoly n S` has degree $2n$ with all roots in `Metric.closedBall 0 R`, then
`derivative S` has no zeros outside `Metric.closedBall 0 R`. -/
theorem lemma2_1_closedBall {n : ℕ} (hn : 0 < n) {R : ℝ} (hR : 0 < R) {S : LaurentPolynomial ℂ}
    (hS : S ∈ trigPolySubmodule n) (hdeg : (associatedPoly n S).natDegree = 2 * n)
    (hroots : ∀ w ∈ (associatedPoly n S).roots, w ∈ Metric.closedBall (0 : ℂ) R) :
    ∀ a : ℂ, a ∉ Metric.closedBall (0 : ℂ) R → evalComplex (derivative S) a ≠ 0 := by
  intro a ha_out
  have ha_gt : R < ‖a‖ := by
    simpa [Metric.mem_closedBall, dist_zero_right, not_le] using ha_out
  have ha_pos : 0 < ‖a‖ := lt_trans hR ha_gt
  have hroots' : ∀ w ∈ (associatedPoly n S).roots, w ∈ Metric.ball (0 : ℂ) ‖a‖ := fun w hw ↦ by
    have hwR : ‖w‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hroots w hw
    simpa [Metric.mem_ball, dist_zero_right] using lt_of_le_of_lt hwR ha_gt
  have ha_not_ball : a ∉ Metric.ball (0 : ℂ) ‖a‖ := by
    simp [Metric.mem_ball, dist_zero_right]
  exact lemma2_1_ball hn ha_pos hS hdeg hroots' a ha_not_ball

/-- Unit-disk specialization of `lemma2_1_ball`: when $0 < n$ and `associatedPoly n S` has all
$2n$ zeros in the open unit disk `Metric.ball 0 1`, `derivative S` has no zeros outside
`Metric.ball 0 1`. -/
theorem lemma2_1_openDisk {n : ℕ} (hn : 0 < n) {S : LaurentPolynomial ℂ}
    (hS : S ∈ trigPolySubmodule n) (hdeg : (associatedPoly n S).natDegree = 2 * n)
    (hroots : ∀ w ∈ (associatedPoly n S).roots, w ∈ Metric.ball (0 : ℂ) 1) :
    ∀ a : ℂ, a ∉ Metric.ball (0 : ℂ) 1 → evalComplex (derivative S) a ≠ 0 :=
  lemma2_1_ball hn zero_lt_one hS hdeg hroots

/-- Closed-unit-disk specialization of `lemma2_1_closedBall`: when $0 < n$ and
`associatedPoly n S` has all $2n$ zeros in the closed unit disk `Metric.closedBall 0 1`,
`derivative S` has no zeros outside `Metric.closedBall 0 1`. -/
theorem lemma2_1_closedDisk {n : ℕ} (hn : 0 < n) {S : LaurentPolynomial ℂ}
    (hS : S ∈ trigPolySubmodule n) (hdeg : (associatedPoly n S).natDegree = 2 * n)
    (hroots : ∀ w ∈ (associatedPoly n S).roots, w ∈ Metric.closedBall (0 : ℂ) 1) :
    ∀ a : ℂ, a ∉ Metric.closedBall (0 : ℂ) 1 → evalComplex (derivative S) a ≠ 0 :=
  lemma2_1_closedBall hn zero_lt_one hS hdeg hroots

/-- Root-multiset form of `lemma2_1_ball`: if `associatedPoly n S` has degree $2n$ and all roots in
`Metric.ball 0 R` ($R > 0$), then all roots of `associatedPoly n (T 1 * derivative S)` also lie in
`Metric.ball 0 R`. -/
theorem roots_associatedPoly_T_one_mul_derivative_mem_ball {n : ℕ} (hn : 0 < n) {R : ℝ}
    (hR : 0 < R) {S : LaurentPolynomial ℂ} (hS : S ∈ trigPolySubmodule n)
    (hdeg : (associatedPoly n S).natDegree = 2 * n)
    (hroots : ∀ w ∈ (associatedPoly n S).roots, w ∈ Metric.ball (0 : ℂ) R) :
    ∀ w ∈ (associatedPoly n (T 1 * derivative S)).roots, w ∈ Metric.ball (0 : ℂ) R := by
  intro w hw
  rcases eq_or_ne w 0 with rfl | hw0
  · simpa [Metric.mem_ball, dist_zero_right] using hR
  · have hQ0 : associatedPoly n (T 1 * derivative S) ≠ 0 := Polynomial.ne_zero_of_mem_roots hw
    have heval0 : (associatedPoly n (T 1 * derivative S)).eval w = 0 :=
      (Polynomial.mem_roots hQ0).mp hw
    rw [eval_associatedPoly (T_one_mul_derivative_mem_trigPolySubmodule hS) hw0,
      evalComplex_mul hw0, evalComplex_T, zpow_one] at heval0
    have hdw0 : evalComplex (derivative S) w = 0 := by
      rcases mul_eq_zero.mp heval0 with hpow | hmul
      · exact (pow_ne_zero n hw0 hpow).elim
      · exact (mul_eq_zero.mp hmul).resolve_left hw0
    by_contra hnot
    exact lemma2_1_ball hn hR hS hdeg hroots w hnot hdw0

/-- Root-multiset form of `lemma2_1_closedBall`: if `associatedPoly n S` has degree $2n$ and all
roots in `Metric.closedBall 0 R` ($R > 0$), then all roots of
`associatedPoly n (T 1 * derivative S)` also lie in `Metric.closedBall 0 R`. -/
theorem roots_associatedPoly_T_one_mul_derivative_mem_closedBall {n : ℕ} (hn : 0 < n) {R : ℝ}
    (hR : 0 < R) {S : LaurentPolynomial ℂ} (hS : S ∈ trigPolySubmodule n)
    (hdeg : (associatedPoly n S).natDegree = 2 * n)
    (hroots : ∀ w ∈ (associatedPoly n S).roots, w ∈ Metric.closedBall (0 : ℂ) R) :
    ∀ w ∈ (associatedPoly n (T 1 * derivative S)).roots, w ∈ Metric.closedBall (0 : ℂ) R := by
  intro w hw
  rcases eq_or_ne w 0 with rfl | hw0
  · simpa [Metric.mem_closedBall, dist_zero_right] using hR.le
  · have hQ0 : associatedPoly n (T 1 * derivative S) ≠ 0 := Polynomial.ne_zero_of_mem_roots hw
    have heval0 : (associatedPoly n (T 1 * derivative S)).eval w = 0 :=
      (Polynomial.mem_roots hQ0).mp hw
    rw [eval_associatedPoly (T_one_mul_derivative_mem_trigPolySubmodule hS) hw0,
      evalComplex_mul hw0, evalComplex_T, zpow_one] at heval0
    have hdw0 : evalComplex (derivative S) w = 0 := by
      rcases mul_eq_zero.mp heval0 with hpow | hmul
      · exact (pow_ne_zero n hw0 hpow).elim
      · exact (mul_eq_zero.mp hmul).resolve_left hw0
    by_contra hnot
    exact lemma2_1_closedBall hn hR hS hdeg hroots w hnot hdw0

/-! ### Exterior dominance and circle derivative comparison -/

private lemma eval_reflect_inv_mul_pow (p : Polynomial ℂ) {N : ℕ} (hN : p.natDegree ≤ N)
    {z : ℂ} (hz : z ≠ 0) :
    (p.reflect N).eval z⁻¹ * z ^ N = p.eval z :=
  Polynomial.eval₂_inv_reflect_mul_pow p (RingHom.id ℂ) hz hN

private lemma eval_reflect_eq_pow_mul_eval_inv (p : Polynomial ℂ) {N : ℕ} (hN : p.natDegree ≤ N)
    {w : ℂ} (hw : w ≠ 0) :
    (p.reflect N).eval w = w ^ N * p.eval w⁻¹ := by
  have h := eval_reflect_inv_mul_pow p hN (inv_ne_zero hw)
  rw [inv_inv] at h
  have hwn : w ^ N ≠ 0 := pow_ne_zero N hw
  calc
    (p.reflect N).eval w = ((p.reflect N).eval w * (w⁻¹) ^ N) * w ^ N := by
        rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hw, one_pow, mul_one]
    _ = p.eval w⁻¹ * w ^ N := by rw [h]
    _ = w ^ N * p.eval w⁻¹ := mul_comm _ _

private lemma eval_zero_eq_coeff_zero (p : Polynomial ℂ) : p.eval 0 = p.coeff 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => cases n <;> simp

private lemma norm_eval_le_of_sphere_le_no_circle_roots {P R : Polynomial ℂ} (hR0 : R ≠ 0)
    (hroots : ∀ w ∈ R.roots, ‖w‖ < 1) (hdeg : P.natDegree ≤ R.natDegree)
    (hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖P.eval z‖ ≤ ‖R.eval z‖) :
    ∀ z : ℂ, 1 ≤ ‖z‖ → ‖P.eval z‖ ≤ ‖R.eval z‖ := by
  let N := R.natDegree
  let P_rev := P.reflect N
  let R_rev := R.reflect N
  have hR_rev_ne : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, R_rev.eval w ≠ 0 := by
    intro w hw h0
    rcases eq_or_ne w 0 with rfl | hw0
    · have hcoeff : R_rev.eval 0 = R.leadingCoeff := by
        rw [eval_zero_eq_coeff_zero, show R_rev = R.reflect N from rfl,
          Polynomial.coeff_reflect, Polynomial.revAt_zero]
        rfl
      rw [hcoeff] at h0
      exact hR0 (Polynomial.leadingCoeff_eq_zero.mp h0)
    · have heval := eval_reflect_eq_pow_mul_eval_inv R le_rfl hw0
      rw [show R.reflect N = R_rev from rfl, h0] at heval
      have hRinv : R.eval w⁻¹ = 0 := (mul_eq_zero.mp heval.symm).resolve_left (pow_ne_zero N hw0)
      have hmem : w⁻¹ ∈ R.roots := (Polynomial.mem_roots hR0).mpr hRinv
      have hlt : ‖w⁻¹‖ < 1 := hroots w⁻¹ hmem
      have hw_le : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      rw [norm_inv, inv_lt_one_iff₀] at hlt
      rcases hlt with hneg | hgt
      · exact (not_lt.mpr hneg hw_pos).elim
      · exact (lt_irrefl (1 : ℝ) (lt_of_lt_of_le hgt hw_le)).elim
  let f : ℂ → ℂ := fun w ↦ P_rev.eval w / R_rev.eval w
  have hd_cl : DifferentiableOn ℂ f (Metric.closedBall (0 : ℂ) 1) :=
    (Polynomial.differentiable P_rev).differentiableOn.div
      (Polynomial.differentiable R_rev).differentiableOn hR_rev_ne
  have hd : DiffContOnCl ℂ f (Metric.ball (0 : ℂ) 1) := by
    refine ⟨hd_cl.mono Metric.ball_subset_closedBall, ?_⟩
    rw [closure_ball (0 : ℂ) one_ne_zero]
    exact hd_cl.continuousOn
  have hfrontier : ∀ w ∈ frontier (Metric.ball (0 : ℂ) 1), ‖f w‖ ≤ 1 := by
    intro w hw
    rw [frontier_ball (0 : ℂ) one_ne_zero] at hw
    have hw_norm : ‖w‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hw
    have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (hw_norm.symm ▸ one_ne_zero)
    have hwinv_mem : w⁻¹ ∈ Metric.sphere (0 : ℂ) 1 := by
      simp [norm_inv, hw_norm]
    have hR_pos : 0 < ‖R_rev.eval w‖ :=
      norm_pos_iff.mpr (hR_rev_ne w (Metric.sphere_subset_closedBall hw))
    have hP_norm : ‖P_rev.eval w‖ = ‖P.eval w⁻¹‖ := by
      rw [show P_rev = P.reflect N from rfl, eval_reflect_eq_pow_mul_eval_inv P hdeg hw0,
        norm_mul, norm_pow, hw_norm, one_pow, one_mul]
    have hR_norm : ‖R_rev.eval w‖ = ‖R.eval w⁻¹‖ := by
      rw [show R_rev = R.reflect N from rfl, eval_reflect_eq_pow_mul_eval_inv R le_rfl hw0,
        norm_mul, norm_pow, hw_norm, one_pow, one_mul]
    change ‖P_rev.eval w / R_rev.eval w‖ ≤ 1
    rw [norm_div, div_le_one hR_pos, hP_norm, hR_norm]
    exact hsphere w⁻¹ hwinv_mem
  intro z hz
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (lt_of_lt_of_le zero_lt_one hz).ne'
  have hzinv_mem : z⁻¹ ∈ closure (Metric.ball (0 : ℂ) 1) := by
    rw [closure_ball (0 : ℂ) one_ne_zero, Metric.mem_closedBall, dist_zero_right, norm_inv]
    exact inv_le_one_of_one_le₀ hz
  have hf_bound : ‖f z⁻¹‖ ≤ 1 :=
    Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hd hfrontier hzinv_mem
  have hzinv_cl : z⁻¹ ∈ Metric.closedBall (0 : ℂ) 1 := by
    simpa [closure_ball (0 : ℂ) one_ne_zero] using hzinv_mem
  have hR_pos : 0 < ‖R_rev.eval z⁻¹‖ := norm_pos_iff.mpr (hR_rev_ne z⁻¹ hzinv_cl)
  have hrev_le : ‖P_rev.eval z⁻¹‖ ≤ ‖R_rev.eval z⁻¹‖ := by
    change ‖P_rev.eval z⁻¹ / R_rev.eval z⁻¹‖ ≤ 1 at hf_bound
    rwa [norm_div, div_le_one hR_pos] at hf_bound
  have hmul : ‖P_rev.eval z⁻¹‖ * ‖z ^ N‖ ≤ ‖R_rev.eval z⁻¹‖ * ‖z ^ N‖ :=
    mul_le_mul_of_nonneg_right hrev_le (norm_nonneg _)
  rw [← norm_mul, ← norm_mul, show P_rev = P.reflect N from rfl,
    show R_rev = R.reflect N from rfl, eval_reflect_inv_mul_pow P hdeg hz0,
    eval_reflect_inv_mul_pow R le_rfl hz0] at hmul
  exact hmul

/-- If $R \in \mathbb{C}[X]$ is nonzero with all roots in $\overline{D}$,
$\deg P \le \deg R$, and $|P(z)| \le |R(z)|$ on $\partial D$, then $|P(z)| \le |R(z)|$ for all
$|z| \ge 1$. -/
theorem norm_eval_le_of_sphere_le {P R : Polynomial ℂ} (hR0 : R ≠ 0)
    (hroots : ∀ w ∈ R.roots, ‖w‖ ≤ 1) (hdeg : P.natDegree ≤ R.natDegree)
    (hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖P.eval z‖ ≤ ‖R.eval z‖) :
    ∀ z : ℂ, 1 ≤ ‖z‖ → ‖P.eval z‖ ≤ ‖R.eval z‖ := by
  classical
  have hstrong : ∀ k : ℕ, ∀ P R : Polynomial ℂ,
      (R.roots.filter fun w ↦ ‖w‖ = 1).card = k →
      R ≠ 0 → (∀ w ∈ R.roots, ‖w‖ ≤ 1) → P.natDegree ≤ R.natDegree →
      (∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖P.eval z‖ ≤ ‖R.eval z‖) →
      ∀ z : ℂ, 1 ≤ ‖z‖ → ‖P.eval z‖ ≤ ‖R.eval z‖ := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro P R hk hR0 hroots hdeg hsphere
      rcases eq_or_ne P 0 with rfl | hP0
      · intro z _
        simp
      · rcases eq_or_ne k 0 with rfl | hk0
        · have hlt : ∀ w ∈ R.roots, ‖w‖ < 1 := by
            intro w hw
            refine lt_of_le_of_ne (hroots w hw) fun hweq ↦ ?_
            have hmem : w ∈ R.roots.filter fun u ↦ ‖u‖ = 1 :=
              Multiset.mem_filter.mpr ⟨hw, hweq⟩
            have hpos : 0 < (R.roots.filter fun u ↦ ‖u‖ = 1).card :=
              Multiset.card_pos_iff_exists_mem.mpr ⟨w, hmem⟩
            omega
          exact norm_eval_le_of_sphere_le_no_circle_roots hR0 hlt hdeg hsphere
        · have hpos : 0 < (R.roots.filter fun u ↦ ‖u‖ = 1).card := by omega
          rcases Multiset.card_pos_iff_exists_mem.mp hpos with ⟨ζ, hζ_mem⟩
          rcases Multiset.mem_filter.mp hζ_mem with ⟨hζ_root, hζ_norm⟩
          have hζ_sphere : ζ ∈ Metric.sphere (0 : ℂ) 1 := by
            simpa [Metric.mem_sphere, dist_zero_right] using hζ_norm
          have hRζ : R.eval ζ = 0 := (Polynomial.mem_roots hR0).mp hζ_root
          have hPζ : P.eval ζ = 0 := by
            have hle := hsphere ζ hζ_sphere
            rw [hRζ, norm_zero] at hle
            exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
          rcases Polynomial.dvd_iff_isRoot.mpr hRζ with ⟨R₁, hR_eq⟩
          rcases Polynomial.dvd_iff_isRoot.mpr hPζ with ⟨P₁, hP_eq⟩
          have hlin0 : (Polynomial.X - Polynomial.C ζ : Polynomial ℂ) ≠ 0 :=
            Polynomial.X_sub_C_ne_zero ζ
          have hR₁0 : R₁ ≠ 0 := by
            intro h0
            rw [h0, mul_zero] at hR_eq
            exact hR0 hR_eq
          have hP₁0 : P₁ ≠ 0 := by
            intro h0
            rw [h0, mul_zero] at hP_eq
            exact hP0 hP_eq
          have hdeg₁ : P₁.natDegree ≤ R₁.natDegree := by
            have hP_deg : P.natDegree = 1 + P₁.natDegree := by
              rw [hP_eq, Polynomial.natDegree_mul hlin0 hP₁0, Polynomial.natDegree_X_sub_C]
            have hR_deg : R.natDegree = 1 + R₁.natDegree := by
              rw [hR_eq, Polynomial.natDegree_mul hlin0 hR₁0, Polynomial.natDegree_X_sub_C]
            omega
          have hroots_eq : R.roots = {ζ} + R₁.roots := by
            rw [hR_eq, Polynomial.roots_mul (mul_ne_zero hlin0 hR₁0), Polynomial.roots_X_sub_C]
          have hroots₁ : ∀ w ∈ R₁.roots, ‖w‖ ≤ 1 := fun w hw ↦
            hroots w (by rw [hroots_eq]; exact Multiset.mem_add.mpr (Or.inr hw))
          have hk₁ : (R₁.roots.filter fun w ↦ ‖w‖ = 1).card < k := by
            have hfilt : R.roots.filter (fun w ↦ ‖w‖ = 1) =
                ({ζ} : Multiset ℂ) + (R₁.roots.filter fun w ↦ ‖w‖ = 1) := by
              rw [hroots_eq, Multiset.filter_add]
              congr 1
              simp [Multiset.filter_singleton, hζ_norm]
            have hcard_eq : k = 1 + (R₁.roots.filter fun w ↦ ‖w‖ = 1).card := by
              rw [← hk, hfilt, Multiset.card_add, Multiset.card_singleton]
            omega
          have hsphere₁ : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖P₁.eval z‖ ≤ ‖R₁.eval z‖ := by
            have hoff : ∀ z ∈ Metric.sphere (0 : ℂ) 1, z ≠ ζ → ‖P₁.eval z‖ ≤ ‖R₁.eval z‖ := by
              intro z hz hne
              have hle := hsphere z hz
              rw [hP_eq, hR_eq, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_sub,
                Polynomial.eval_X, Polynomial.eval_C, norm_mul, norm_mul] at hle
              exact le_of_mul_le_mul_left hle (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
            intro z hz
            rcases ne_or_eq z ζ with hne | hzeq
            · exact hoff z hz hne
            · rw [hzeq]
              let γ : ℝ → ℂ := fun t ↦ ζ * Complex.exp ((t : ℂ) * Complex.I)
              let t : ℕ → ℝ := fun m ↦ 1 / ((m + 1 : ℕ) : ℝ)
              have hseq : ∀ m : ℕ, ‖P₁.eval (γ (t m))‖ ≤ ‖R₁.eval (γ (t m))‖ := by
                intro m
                have htm_pos : 0 < t m := by
                  dsimp [t]
                  positivity
                have htm_le : t m ≤ 1 := by
                  simp only [t, one_div]
                  exact inv_le_one_of_one_le₀ (by norm_cast; omega)
                have htm_lt_pi : t m < Real.pi :=
                  lt_of_le_of_lt htm_le (by linarith [Real.pi_gt_three])
                have hsin_pos : 0 < Real.sin (t m) :=
                  Real.sin_pos_of_pos_of_lt_pi htm_pos htm_lt_pi
                have hexp_ne : Complex.exp ((t m : ℂ) * Complex.I) ≠ 1 := by
                  intro h1
                  have him := congrArg Complex.im h1
                  rw [Complex.exp_ofReal_mul_I_im, Complex.one_im] at him
                  linarith
                have hγ_ne : γ (t m) ≠ ζ := by
                  intro hγ
                  apply hexp_ne
                  have hζ0 : ζ ≠ 0 := norm_ne_zero_iff.mp (hζ_norm.symm ▸ one_ne_zero)
                  exact mul_left_cancel₀ hζ0 (by simpa [γ] using hγ)
                have hγ_mem : γ (t m) ∈ Metric.sphere (0 : ℂ) 1 := by
                  simp only [γ, Metric.mem_sphere, dist_zero_right, norm_mul, hζ_norm, one_mul,
                    Complex.norm_exp_ofReal_mul_I]
                exact hoff (γ (t m)) hγ_mem hγ_ne
              have ht_tend : Filter.Tendsto t Filter.atTop (nhds 0) := by
                have ht :=
                  (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp
                    (Filter.tendsto_add_atTop_nat 1)
                simpa only [t, Function.comp_def, Nat.cast_add, Nat.cast_one] using ht
              have hγ_cont : Continuous γ :=
                continuous_const.mul
                  (Complex.continuous_exp.comp
                    (Complex.continuous_ofReal.mul continuous_const))
              have hγ_tend : Filter.Tendsto (fun m ↦ γ (t m)) Filter.atTop (nhds ζ) := by
                have hγ0 : γ 0 = ζ := by simp [γ]
                rw [← hγ0]
                exact hγ_cont.continuousAt.tendsto.comp ht_tend
              have hP_tend : Filter.Tendsto (fun m ↦ ‖P₁.eval (γ (t m))‖) Filter.atTop
                  (nhds ‖P₁.eval ζ‖) :=
                (P₁.continuous.norm.continuousAt.tendsto).comp hγ_tend
              have hR_tend : Filter.Tendsto (fun m ↦ ‖R₁.eval (γ (t m))‖) Filter.atTop
                  (nhds ‖R₁.eval ζ‖) :=
                (R₁.continuous.norm.continuousAt.tendsto).comp hγ_tend
              exact le_of_tendsto_of_tendsto' hP_tend hR_tend hseq
          have hsub := ih _ hk₁ P₁ R₁ rfl hR₁0 hroots₁ hdeg₁ hsphere₁
          intro z hz
          rw [hP_eq, hR_eq, Polynomial.eval_mul, Polynomial.eval_mul, norm_mul, norm_mul]
          exact mul_le_mul_of_nonneg_left (hsub z hz) (norm_nonneg _)
  exact hstrong _ P R rfl hR0 hroots hdeg hsphere

/-- If $V, T \in \mathcal{T}_n^c$, `associatedPoly n V` has degree $2n$ with all zeros in
$\overline{D}$, and $|T(z)| \le |V(z)|$ on $\partial D$, then $|T'(z)| \le |V'(z)|$ on
$\partial D$. -/
theorem lemma2_2 {n : ℕ} {V T : LaurentPolynomial ℂ}
    (hV : V ∈ trigPolySubmodule n) (hT : T ∈ trigPolySubmodule n)
    (hdegV : (associatedPoly n V).natDegree = 2 * n)
    (hrootsV : ∀ w ∈ (associatedPoly n V).roots, w ∈ Metric.closedBall (0 : ℂ) 1)
    (hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖evalComplex T z‖ ≤ ‖evalComplex V z‖) :
    ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      ‖evalComplex (derivative T) z‖ ≤ ‖evalComplex (derivative V) z‖ := by
  rcases eq_or_ne n 0 with rfl | hn0
  · intro z _
    rw [derivative_eq_zero_of_mem_zero hT, derivative_eq_zero_of_mem_zero hV]
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    have hV0 : associatedPoly n V ≠ 0 := by
      intro h0
      have hd : (associatedPoly n V).natDegree = 0 := by simp [h0]
      omega
    let R₂ := associatedPoly n V
    let Q₂ := associatedPoly n T
    have hrootsV_norm : ∀ w ∈ R₂.roots, ‖w‖ ≤ 1 := fun w hw ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using hrootsV w hw
    have hdeg_le : Q₂.natDegree ≤ R₂.natDegree := by
      rw [show R₂ = associatedPoly n V from rfl, hdegV]
      exact natDegree_associatedPoly_le hT
    have hsphere_poly : ∀ ζ ∈ Metric.sphere (0 : ℂ) 1, ‖Q₂.eval ζ‖ ≤ ‖R₂.eval ζ‖ := by
      intro ζ hζ
      have hζ_norm : ‖ζ‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
      rw [show Q₂ = associatedPoly n T from rfl, show R₂ = associatedPoly n V from rfl,
        norm_eval_associatedPoly_of_norm_eq_one hT hζ_norm,
        norm_eval_associatedPoly_of_norm_eq_one hV hζ_norm]
      exact hsphere ζ hζ
    have hpoly_ext : ∀ ζ : ℂ, 1 ≤ ‖ζ‖ → ‖Q₂.eval ζ‖ ≤ ‖R₂.eval ζ‖ :=
      norm_eval_le_of_sphere_le hV0 hrootsV_norm hdeg_le hsphere_poly
    have hext_deriv : ∀ z : ℂ, 1 < ‖z‖ →
        ‖evalComplex (derivative T) z‖ ≤ ‖evalComplex (derivative V) z‖ := by
      intro z hz
      have hpert : ∀ α : ℂ, ‖α‖ < 1 → evalComplex (derivative (V - α • T)) z ≠ 0 := by
        intro α hα
        let S := V - α • T
        have hS : S ∈ trigPolySubmodule n :=
          (trigPolySubmodule n).sub_mem hV ((trigPolySubmodule n).smul_mem α hT)
        let P := associatedPoly n S
        have hP_eq : P = R₂ - α • Q₂ := by
          simp [P, S, R₂, Q₂]
        let R : ℝ := (1 + ‖z‖) / 2
        have h1R : 1 < R := by dsimp [R]; linarith
        have hRz : R < ‖z‖ := by dsimp [R]; linarith
        have hR_pos : 0 < R := lt_trans zero_lt_one h1R
        have hf_an : AnalyticOnNhd ℂ (fun ζ ↦ R₂.eval ζ) (Metric.closedBall 0 R) :=
          (AnalyticOnNhd.eval_polynomial R₂).mono (Set.subset_univ _)
        have hg_an : AnalyticOnNhd ℂ (fun ζ ↦ P.eval ζ) (Metric.closedBall 0 R) :=
          (AnalyticOnNhd.eval_polynomial P).mono (Set.subset_univ _)
        have hs_rouche :
            ∀ ζ ∈ Metric.sphere (0 : ℂ) R, ‖R₂.eval ζ - P.eval ζ‖ < ‖R₂.eval ζ‖ := by
          intro ζ hζ
          have hζ_norm : ‖ζ‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
          have hζ_gt1 : 1 < ‖ζ‖ := hζ_norm ▸ h1R
          have hR₂_ne : R₂.eval ζ ≠ 0 := by
            intro h0
            have hmem : ζ ∈ R₂.roots := (Polynomial.mem_roots hV0).mpr h0
            have hle1 := hrootsV_norm ζ hmem
            linarith
          have hR₂_pos : 0 < ‖R₂.eval ζ‖ := norm_pos_iff.mpr hR₂_ne
          have hdiff : R₂.eval ζ - P.eval ζ = α * Q₂.eval ζ := by
            rw [hP_eq, Polynomial.eval_sub, Polynomial.eval_smul, smul_eq_mul, sub_sub_cancel]
          rw [hdiff, norm_mul]
          have hle_ext := hpoly_ext ζ hζ_gt1.le
          calc
            ‖α‖ * ‖Q₂.eval ζ‖ ≤ ‖α‖ * ‖R₂.eval ζ‖ :=
                mul_le_mul_of_nonneg_left hle_ext (norm_nonneg _)
            _ < 1 * ‖R₂.eval ζ‖ := mul_lt_mul_of_pos_right hα hR₂_pos
            _ = ‖R₂.eval ζ‖ := one_mul _
        have hP0 : P ≠ 0 := by
          intro h0
          have hmem : (R : ℂ) ∈ Metric.sphere (0 : ℂ) R := by
            simp [Complex.norm_real, abs_of_pos hR_pos]
          have hlt := hs_rouche (R : ℂ) hmem
          rw [h0, Polynomial.eval_zero, sub_zero] at hlt
          exact lt_irrefl _ hlt
        have hrouche := TauCeti.rouche hf_an hg_an hs_rouche
        rw [finsum_analyticOrderNatAt_eval_ball_poly hV0 0 R,
          finsum_analyticOrderNatAt_eval_ball_poly hP0 0 R] at hrouche
        have hR₂_filt : (R₂.roots.filter fun w ↦ dist w 0 < R) = R₂.roots := by
          refine Multiset.filter_eq_self.mpr fun w hw ↦ ?_
          rw [dist_zero_right]
          exact lt_of_le_of_lt (hrootsV_norm w hw) h1R
        have hP_card : (P.roots.filter fun w ↦ dist w 0 < R).card = 2 * n := by
          rw [← hrouche, hR₂_filt, IsAlgClosed.card_roots_eq_natDegree,
            show R₂ = associatedPoly n V from rfl, hdegV]
        have hP_le : P.natDegree ≤ 2 * n := natDegree_associatedPoly_le hS
        have hP_roots_card : P.roots.card = P.natDegree := IsAlgClosed.card_roots_eq_natDegree
        have hsplit : P.roots.card =
            (P.roots.filter fun w ↦ dist w 0 < R).card +
              (P.roots.filter fun w ↦ ¬ dist w 0 < R).card := by
          rw [← Multiset.card_add, Multiset.filter_add_not]
        have hdegP : P.natDegree = 2 * n := by omega
        have hnot0 : (P.roots.filter fun w ↦ ¬ dist w 0 < R).card = 0 := by omega
        have hP_roots : ∀ w ∈ P.roots, w ∈ Metric.ball (0 : ℂ) R := by
          intro w hw
          rw [Metric.mem_ball]
          by_contra hnot
          have hmem : w ∈ P.roots.filter fun u ↦ ¬ dist u 0 < R :=
            Multiset.mem_filter.mpr ⟨hw, hnot⟩
          have hpos := Multiset.card_pos_iff_exists_mem.mpr ⟨w, hmem⟩
          omega
        have hz_not_ball : z ∉ Metric.ball (0 : ℂ) R := by
          simpa [Metric.mem_ball, dist_zero_right, not_lt] using hRz.le
        exact lemma2_1_ball hn hR_pos hS hdegP hP_roots z hz_not_ball
      by_contra hlt
      rw [not_le] at hlt
      have hdT0 : evalComplex (derivative T) z ≠ 0 :=
        norm_ne_zero_iff.mp (lt_of_le_of_lt (norm_nonneg _) hlt).ne'
      let α := evalComplex (derivative V) z / evalComplex (derivative T) z
      have hα_norm : ‖α‖ < 1 := by
        dsimp [α]
        rwa [norm_div, div_lt_one (norm_pos_iff.mpr hdT0)]
      have hne := hpert α hα_norm
      have hzero : evalComplex (derivative (V - α • T)) z = 0 := by
        rw [map_sub, map_smul, evalComplex_sub, evalComplex_smul]
        dsimp [α]
        field_simp [hdT0]
        ring
      exact hne hzero
    intro z hz
    have hz_norm : ‖z‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (hz_norm.symm ▸ one_ne_zero)
    let rseq : ℕ → ℝ := fun k ↦ 1 + ((k + 1 : ℕ) : ℝ)⁻¹
    let zseq : ℕ → ℂ := fun k ↦ (rseq k : ℂ) * z
    have hseq_bound : ∀ k : ℕ,
        ‖evalComplex (derivative T) (zseq k)‖ ≤ ‖evalComplex (derivative V) (zseq k)‖ := by
      intro k
      refine hext_deriv (zseq k) ?_
      have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)⁻¹ := by positivity
      have hr_gt : 1 < rseq k := by dsimp [rseq]; linarith
      have hzseq_norm : ‖zseq k‖ = rseq k := by
        simp only [zseq, norm_mul, Complex.norm_real, Real.norm_eq_abs, hz_norm, mul_one,
          abs_of_pos (lt_trans zero_lt_one hr_gt)]
      linarith
    have hr_tend : Filter.Tendsto rseq Filter.atTop (nhds 1) := by
      have h0 : Filter.Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹) Filter.atTop (nhds 0) := by
        have ht :=
          (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
        simpa only [Function.comp_def, one_div, Nat.cast_add, Nat.cast_one] using ht
      simpa [rseq] using tendsto_const_nhds.add h0
    have hz_tend : Filter.Tendsto zseq Filter.atTop (nhds z) := by
      have h1 : (1 : ℂ) * z = z := one_mul z
      rw [← h1]
      exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hr_tend).mul tendsto_const_nhds
    have hT_cont : ContinuousAt (evalComplex (derivative T)) z :=
      (continuousOn_evalComplex (derivative T)).continuousAt
        (isOpen_compl_singleton.mem_nhds hz0)
    have hV_cont : ContinuousAt (evalComplex (derivative V)) z :=
      (continuousOn_evalComplex (derivative V)).continuousAt
        (isOpen_compl_singleton.mem_nhds hz0)
    exact le_of_tendsto_of_tendsto'
      (hT_cont.norm.tendsto.comp hz_tend)
      (hV_cont.norm.tendsto.comp hz_tend)
      hseq_bound

end Papers.arxiv_1904_11887

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sama Arjika, Manuel Calixto, Julio
   Guerrero, "Quantum statistical properties of multiphoton hypergeometric coherent states and
   the discrete circle representation", arXiv:1910.08180 (v1), https://arxiv.org/abs/1910.08180,
   DOI: https://doi.org/10.1063/1.5099683. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_1910_08180.NonlinearOscillator

import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# $k$-Hypercat States, Circulant Gram Diagonalization, and Eigenspace Completeness

This module builds on `Papers.arxiv_1910_08180.NonlinearOscillator` to formalize multiphoton
hypergeometric Schr\"odinger cat states ($k$-hypercats), the discrete Fourier diagonalization of
their circulant Gram matrix, the discrete circle superposition representation, mutual
orthonormality, and the complete $z^k$-eigenspace basis characterization for $\hat{a}_f^k$ under
standard Lean axioms. Continuous circle integrals and Appendix B hypergeometric reductions are in
`Papers.arxiv_1910_08180.KHypercatCircle` and `Papers.arxiv_1910_08180.KHypercatAppendixB`.

## Main declarations

* `Papers.arxiv_1910_08180.sum_exp_two_pi_mul_I_div`,
  `Papers.arxiv_1910_08180.kHypercatSeries`, `Papers.arxiv_1910_08180.kHypercatNorm`,
  `Papers.arxiv_1910_08180.nonlinearKCatNorm`, `Papers.arxiv_1910_08180.hypercatGramMatrix`:
  roots-of-unity orthogonality, $k$-hypercat normalization series, and the circulant Gram matrix
  with DFT eigenvectors and eigenvalues.
* `Papers.arxiv_1910_08180.nonlinearKCat`, `Papers.arxiv_1910_08180.kHypercat`,
  `Papers.arxiv_1910_08180.kHypercat_eq_dft_superposition`,
  `Papers.arxiv_1910_08180.inner_kHypercat`,
  `Papers.arxiv_1910_08180.orthonormal_kHypercat`,
  `Papers.arxiv_1910_08180.pMapPow_fAnnihilationOp_kHypercat`,
  `Papers.arxiv_1910_08180.eq_sum_kHypercat_of_pMapPow_eigenstate`,
  `Papers.arxiv_1910_08180.eq_sum_fockKet_of_pMapPow_fAnnihilationOp_zero`: definition of
  $k$-hypercats, discrete circle superposition, overlap and orthonormality, and complete
  $z^k$-eigenspace and zero-kernel basis characterizations for $\hat{a}_f^k$.

## Source correspondence

* Section III.A, Eqs. (22)--(28) and Proposition 2: `sum_exp_two_pi_mul_I_div`,
  `kHypercatSeries`, `kHypercatNorm`, `hypercatGramMatrix`, `hypercatGramMatrix_mulVec_dft`,
  `kHypercat`, `kHypercat_eq_dft_superposition`, `inner_kHypercat`, `orthonormal_kHypercat`,
  `pMapPow_fAnnihilationOp_kHypercat`, `eq_sum_kHypercat_of_pMapPow_eigenstate`.

## Formalization notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_1910_08180

open Filter MeasureTheory
open scoped Topology ComplexConjugate BigOperators InnerProductSpace

/-! ### 1. Roots-of-Unity Orthogonality and $k$-Hypercat Normalization Series -/

/-- Integer roots-of-unity orthogonality sum:
$\sum_{l=0}^{k-1} \exp(2 \pi i m l / k) = k\,\delta_{k \mid m}$. -/
theorem sum_exp_two_pi_mul_I_div_int {k : ℕ} (hk : 1 ≤ k) (m : ℤ) :
    (∑ l ∈ Finset.range k,
        Complex.exp (2 * Real.pi * Complex.I * m * l / k)) =
      if (k : ℤ) ∣ m then (k : ℂ) else 0 := by
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * m / k)
  have hsum :
      (∑ l ∈ Finset.range k, Complex.exp (2 * Real.pi * Complex.I * m * l / k)) =
        ∑ l ∈ Finset.range k, ω ^ l := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  rw [hsum]
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hωk : ω ^ k = 1 := by
    rw [← Complex.exp_nat_mul]
    have hexp : (k : ℂ) * (2 * Real.pi * Complex.I * m / k) =
        (m : ℂ) * (2 * Real.pi * Complex.I) := by
      field_simp
    rw [hexp, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
  have hω_one : ω = 1 ↔ (k : ℤ) ∣ m := by
    rw [Complex.exp_eq_one_iff]
    constructor
    · rintro ⟨q, hq⟩
      have hre : (m : ℂ) = (q : ℂ) * (k : ℂ) := by
        have hq' := congrArg (fun u : ℂ ↦ u * (k : ℂ)) hq
        have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have hmul : (2 * (Real.pi : ℂ) * Complex.I) * (m : ℂ) =
            (2 * (Real.pi : ℂ) * Complex.I) * ((q : ℂ) * (k : ℂ)) := by
          calc
            (2 * (Real.pi : ℂ) * Complex.I) * (m : ℂ) =
                (2 * Real.pi * Complex.I * m / k) * k := by field_simp
            _ = (q * (2 * Real.pi * Complex.I)) * k := hq'
            _ = (2 * (Real.pi : ℂ) * Complex.I) * ((q : ℂ) * (k : ℂ)) := by ring
        exact mul_left_cancel₀ hpi hmul
      have hmz : m = q * (k : ℤ) := by exact_mod_cast hre
      exact ⟨q, by rw [hmz, mul_comm]⟩
    · rintro ⟨q, rfl⟩
      refine ⟨q, ?_⟩
      push_cast
      field_simp
  split_ifs with hdvd
  · have hω : ω = 1 := hω_one.mpr hdvd
    simp [hω]
  · have hω : ω ≠ 1 := fun h ↦ hdvd (hω_one.mp h)
    rw [geom_sum_eq hω, hωk, sub_self, zero_div]

/-- Natural-number roots-of-unity orthogonality relation:
$\sum_{l=0}^{k-1} \exp(2 \pi i (n - j) l / k) = k\,\delta_{n \bmod k,\, j \bmod k}$. -/
theorem sum_exp_two_pi_mul_I_div {k : ℕ} (hk : 1 ≤ k) (n j : ℕ) :
    (∑ l ∈ Finset.range k,
        Complex.exp (2 * Real.pi * Complex.I * ((n : ℤ) - (j : ℤ)) * l / k)) =
      if n % k = j % k then (k : ℂ) else 0 := by
  have hcast :
      (∑ l ∈ Finset.range k,
          Complex.exp (2 * Real.pi * Complex.I * ((n : ℤ) - (j : ℤ)) * l / k)) =
        ∑ l ∈ Finset.range k,
          Complex.exp (2 * Real.pi * Complex.I *
            ((((n : ℤ) - (j : ℤ)) : ℤ) : ℂ) * l / k) := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    congr 1
    push_cast
    ring
  rw [hcast, sum_exp_two_pi_mul_I_div_int hk ((n : ℤ) - (j : ℤ))]
  have hdvd : (k : ℤ) ∣ ((n : ℤ) - (j : ℤ)) ↔ n % k = j % k := by
    rw [← Int.modEq_iff_dvd, Int.ModEq]
    norm_cast
    exact eq_comm
  simp [hdvd]

/-- Conjugate-sign variant of the natural-number roots-of-unity orthogonality relation:
$\sum_{l=0}^{k-1} \exp(-2 \pi i j l / k) \exp(2 \pi i n l / k) =
k\,\delta_{n \bmod k,\, j \bmod k}$. -/
theorem sum_exp_neg_mul_exp_eq {k : ℕ} (hk : 1 ≤ k) (n j : ℕ) :
    (∑ l ∈ Finset.range k,
        Complex.exp (-2 * Real.pi * Complex.I * j * l / k) *
          Complex.exp (2 * Real.pi * Complex.I * n * l / k)) =
      if n % k = j % k then (k : ℂ) else 0 := by
  calc
    (∑ l ∈ Finset.range k,
        Complex.exp (-2 * Real.pi * Complex.I * j * l / k) *
          Complex.exp (2 * Real.pi * Complex.I * n * l / k)) =
      ∑ l ∈ Finset.range k,
        Complex.exp (2 * Real.pi * Complex.I * ((n : ℤ) - (j : ℤ)) * l / k) := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    _ = if n % k = j % k then (k : ℂ) else 0 := sum_exp_two_pi_mul_I_div hk n j

/-- Complex $k$-hypercat normalization series
${}_p^k F_q^j(\alpha, \beta; w) = \sum_{n=0}^\infty \frac{w^{nk + j}}{{}_p\rho_q(nk + j)}$. -/
def kHypercatSeries {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (k j : ℕ) (w : ℂ) : ℂ :=
  ∑' n : ℕ, w ^ (n * k + j) / (hypergeomRho α β (n * k + j) : ℂ)

/-- Unfolding identity for `kHypercatSeries`. -/
theorem kHypercatSeries_def {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ)
    (k j : ℕ) (w : ℂ) :
    kHypercatSeries α β k j w =
      ∑' n : ℕ, w ^ (n * k + j) / (hypergeomRho α β (n * k + j) : ℂ) := rfl

/-- Real $k$-hypercat normalization series
${}_p^k F_q^j(\alpha, \beta; x) = \sum_{n=0}^\infty \frac{x^{nk + j}}{{}_p\rho_q(nk + j)}$. -/
def kHypercatNorm {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (k j : ℕ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, x ^ (n * k + j) / hypergeomRho α β (n * k + j)

/-- Unfolding identity for `kHypercatNorm`. -/
theorem kHypercatNorm_def {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ)
    (k j : ℕ) (x : ℝ) :
    kHypercatNorm α β k j x =
      ∑' n : ℕ, x ^ (n * k + j) / hypergeomRho α β (n * k + j) := rfl

/-- Normalization series of a general nonlinear $f$-oscillator $k$-cat state:
$\mathcal{N}_{f,k,j}(r) = \sum_{n=0}^\infty \frac{r^{2(nk+j)}}{(nk+j)!\,|f(nk+j)!|^2}$. -/
def nonlinearKCatNorm (f : ℕ → ℂ) (k j : ℕ) (r : ℝ) : ℝ :=
  ∑' n : ℕ, r ^ (2 * (n * k + j)) /
    (((n * k + j).factorial : ℝ) * ‖deformedFactorial f (n * k + j)‖ ^ 2)

/-- Unfolding identity for `nonlinearKCatNorm`. -/
theorem nonlinearKCatNorm_def (f : ℕ → ℂ) (k j : ℕ) (r : ℝ) :
    nonlinearKCatNorm f k j r =
      ∑' n : ℕ, r ^ (2 * (n * k + j)) /
        (((n * k + j).factorial : ℝ) * ‖deformedFactorial f (n * k + j)‖ ^ 2) := rfl

/-- Compatibility of `kHypercatSeries` and `kHypercatNorm` on real arguments. -/
@[simp, grind =]
theorem kHypercatSeries_ofReal {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ)
    (k j : ℕ) (x : ℝ) :
    kHypercatSeries α β k j (x : ℂ) = (kHypercatNorm α β k j x : ℂ) := by
  rw [kHypercatSeries, kHypercatNorm, Complex.ofReal_tsum]
  congr 1 with n
  simp

/-- Complex conjugation symmetry of `kHypercatSeries`. -/
theorem kHypercatSeries_conj {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ)
    (k j : ℕ) (w : ℂ) :
    kHypercatSeries α β k j (starRingEnd ℂ w) = starRingEnd ℂ (kHypercatSeries α β k j w) := by
  rw [kHypercatSeries, kHypercatSeries]
  by_cases hsum : Summable (fun n : ℕ ↦ w ^ (n * k + j) / (hypergeomRho α β (n * k + j) : ℂ))
  · change _ = Complex.conjCLE (∑' n : ℕ, w ^ (n * k + j) / (hypergeomRho α β (n * k + j) : ℂ))
    rw [Complex.conjCLE.map_tsum]
    congr 1 with n
    change (starRingEnd ℂ w) ^ (n * k + j) / (hypergeomRho α β (n * k + j) : ℂ) =
      starRingEnd ℂ (w ^ (n * k + j) / (hypergeomRho α β (n * k + j) : ℂ))
    simp
  · have hsum_conj : ¬ Summable (fun n : ℕ ↦
        (starRingEnd ℂ w) ^ (n * k + j) / (hypergeomRho α β (n * k + j) : ℂ)) := by
      intro hc
      apply hsum
      have hc' : Summable (fun n : ℕ ↦
          Complex.conjCLE (w ^ (n * k + j) / (hypergeomRho α β (n * k + j) : ℂ))) := by
        convert hc using 1
        ext n
        change starRingEnd ℂ (w ^ (n * k + j) / (hypergeomRho α β (n * k + j) : ℂ)) =
          (starRingEnd ℂ w) ^ (n * k + j) / (hypergeomRho α β (n * k + j) : ℂ)
        simp
      exact Complex.conjCLE.summable.mp hc'
    rw [tsum_eq_zero_of_not_summable hsum, tsum_eq_zero_of_not_summable hsum_conj, map_zero]

/-- For $k = 1, j = 0$, `kHypercatSeries` reduces to `genHypergeomSeries`. -/
@[simp, grind =]
theorem kHypercatSeries_one_zero {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (w : ℂ) :
    kHypercatSeries α β 1 0 w = genHypergeomSeries α β w := by
  simp [kHypercatSeries_def, genHypergeomSeries_def]

/-- For $k = 1, j = 0$, `kHypercatNorm` reduces to `genHypergeomReal`. -/
@[simp, grind =]
theorem kHypercatNorm_one_zero {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (x : ℝ) :
    kHypercatNorm α β 1 0 x = genHypergeomReal α β x := by
  simp [kHypercatNorm_def, genHypergeomReal_def]

/-- For $k = 1, j = 0$, `nonlinearKCatNorm` reduces to `nonlinearCoherentNorm`. -/
@[simp, grind =]
theorem nonlinearKCatNorm_one_zero (f : ℕ → ℂ) (r : ℝ) :
    nonlinearKCatNorm f 1 0 r = nonlinearCoherentNorm f r := by
  simp [nonlinearKCatNorm_def, nonlinearCoherentNorm_def]

/-- At $x = 0$, `kHypercatNorm` vanishes for $j > 0$ and equals $1$ for $j = 0$. -/
@[simp, grind =]
theorem kHypercatNorm_at_zero {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) {k : ℕ} (hk : 1 ≤ k)
    (j : ℕ) :
    kHypercatNorm α β k j 0 = if j = 0 then 1 else 0 := by
  split_ifs with hj
  · subst hj
    rw [kHypercatNorm, tsum_eq_single 0]
    · simp
    · intro n hn
      have hnk : n * k ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (Nat.pos_of_ne_zero hn) hk)
      simp [zero_pow hnk]
  · rw [kHypercatNorm]
    have hzero : (fun n : ℕ ↦ (0 : ℝ) ^ (n * k + j) / hypergeomRho α β (n * k + j)) = 0 := by
      ext n
      have hnk : n * k + j ≠ 0 := by omega
      simp [zero_pow hnk]
    rw [hzero]
    exact tsum_zero

private lemma divMod_inj {k : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    Function.Injective (fun n : ℕ ↦ n * k + j) := by
  intro a b hab
  have h1 : a * k = b * k := Nat.add_right_cancel hab
  exact Nat.eq_of_mul_eq_mul_right hk h1

/-- Summability of the real $k$-hypercat subseries from summability of the parent series. -/
theorem summable_kHypercatNorm {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    {k : ℕ} (hk : 1 ≤ k) (j : ℕ) {x : ℝ}
    (hsum : Summable (fun n : ℕ ↦ |x| ^ n / |hypergeomRho α β n|)) :
    Summable (fun n : ℕ ↦ x ^ (n * k + j) / hypergeomRho α β (n * k + j)) := by
  have hsub : Summable (fun n : ℕ ↦ |x| ^ (n * k + j) / |hypergeomRho α β (n * k + j)|) :=
    hsum.comp_injective (divMod_inj hk j)
  refine Summable.of_norm_bounded hsub fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_div, abs_pow]

/-- Summability of the real $k$-hypercat subseries for positive parameter tuples $\alpha, \beta$.
-/
theorem summable_kHypercatNorm_pos {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) {k : ℕ} (hk : 1 ≤ k) (j : ℕ) {x : ℝ}
    (hsum : Summable (fun n : ℕ ↦ |x| ^ n / hypergeomRho α β n)) :
    Summable (fun n : ℕ ↦ x ^ (n * k + j) / hypergeomRho α β (n * k + j)) := by
  refine summable_kHypercatNorm hk j ?_
  convert hsum using 1
  ext n
  rw [abs_of_pos (hypergeomRho_pos hα hβ n)]

/-- Summability of the complex $k$-hypercat subseries from absolute summability of the parent
hypergeometric series. -/
theorem summable_kHypercatSeries {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    {k : ℕ} (hk : 1 ≤ k) (j : ℕ) {w : ℂ}
    (hsum : Summable (fun n : ℕ ↦ ‖w‖ ^ n / |hypergeomRho α β n|)) :
    Summable (fun n : ℕ ↦ w ^ (n * k + j) / (hypergeomRho α β (n * k + j) : ℂ)) := by
  have hsub : Summable (fun n : ℕ ↦ ‖w‖ ^ (n * k + j) / |hypergeomRho α β (n * k + j)|) :=
    hsum.comp_injective (divMod_inj hk j)
  refine Summable.of_norm_bounded hsub fun n ↦ ?_
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs]

/-- Summability of the complex $k$-hypercat subseries for positive parameter tuples. -/
theorem summable_kHypercatSeries_pos {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) {k : ℕ} (hk : 1 ≤ k) (j : ℕ) {w : ℂ}
    (hsum : Summable (fun n : ℕ ↦ ‖w‖ ^ n / hypergeomRho α β n)) :
    Summable (fun n : ℕ ↦ w ^ (n * k + j) / (hypergeomRho α β (n * k + j) : ℂ)) := by
  refine summable_kHypercatSeries hk j ?_
  convert hsum using 1
  ext n
  rw [abs_of_pos (hypergeomRho_pos hα hβ n)]

/-- Strict positivity of `kHypercatNorm` when $k \ge 1$ and either $x > 0$ or $j = 0$. -/
theorem kHypercatNorm_pos {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) {k : ℕ} (hk : 1 ≤ k) (j : ℕ) {x : ℝ}
    (hx : 0 ≤ x) (hpos : 0 < x ∨ j = 0)
    (hsum : Summable (fun n : ℕ ↦ x ^ n / hypergeomRho α β n)) :
    0 < kHypercatNorm α β k j x := by
  have hsub : Summable (fun n : ℕ ↦ x ^ (n * k + j) / hypergeomRho α β (n * k + j)) := by
    refine summable_kHypercatNorm_pos hα hβ hk j ?_
    simpa [abs_of_nonneg hx] using hsum
  have hterm0 : 0 < x ^ (0 * k + j) / hypergeomRho α β (0 * k + j) := by
    refine div_pos ?_ (hypergeomRho_pos hα hβ _)
    rcases hpos with hxp | rfl
    · exact pow_pos hxp _
    · simp
  refine lt_of_lt_of_le hterm0 ?_
  exact Summable.le_tsum hsub 0 fun n _ ↦ div_nonneg (pow_nonneg hx _) (hypergeomRho_pos hα hβ _).le

/-- Strict positivity of `nonlinearKCatNorm` when $r > 0$ or $j = 0$. -/
theorem nonlinearKCatNorm_pos (f : ℕ → ℂ) (k j : ℕ) {r : ℝ} (hpos : 0 < r ∨ j = 0)
    (hsum : Summable (fun n : ℕ ↦
      r ^ (2 * (n * k + j)) /
        (((n * k + j).factorial : ℝ) * ‖deformedFactorial f (n * k + j)‖ ^ 2)))
    (hf : ∀ m, 1 ≤ m → f m ≠ 0) :
    0 < nonlinearKCatNorm f k j r := by
  have h0_pos : 0 < r ^ (2 * (0 * k + j)) /
      (((0 * k + j).factorial : ℝ) * ‖deformedFactorial f (0 * k + j)‖ ^ 2) := by
    have hden : 0 < ((j.factorial : ℝ) * ‖deformedFactorial f j‖ ^ 2) := by
      have hdf : deformedFactorial f j ≠ 0 := deformedFactorial_ne_zero fun m hm1 _ ↦ hf m hm1
      positivity
    simp only [zero_mul, zero_add]
    refine div_pos ?_ hden
    rcases hpos with hr | rfl
    · exact pow_pos hr _
    · simp
  refine lt_of_lt_of_le h0_pos ?_
  refine Summable.le_tsum hsum 0 fun n _ ↦ ?_
  have hpow : 0 ≤ r ^ (2 * (n * k + j)) := by
    rw [pow_mul]
    positivity
  positivity

/-- Residue-class partition of the complex generalized hypergeometric series:
$\sum_{j=0}^{k-1} {}_p^k F_q^j(\alpha, \beta; w) = {}_p F_q(\alpha, \beta; w)$. -/
theorem sum_kHypercatSeries {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ)
    {k : ℕ} (hk : 1 ≤ k) (w : ℂ)
    (hsum : Summable (fun n : ℕ ↦ w ^ n / (hypergeomRho α β n : ℂ))) :
    ∑ j ∈ Finset.range k, kHypercatSeries α β k j w = genHypergeomSeries α β w := by
  have hne : NeZero k := ⟨by omega⟩
  let hequiv : ℕ × Fin k ≃ ℕ := (Nat.divModEquiv k).symm
  let g : ℕ → ℂ := fun m ↦ w ^ m / (hypergeomRho α β m : ℂ)
  have hsum_prod : Summable (fun p : ℕ × Fin k ↦ g (hequiv p)) :=
    (hequiv.summable_iff).mpr hsum
  have hprod : (∑' p : ℕ × Fin k, g (hequiv p)) = ∑' m : ℕ, g m :=
    hequiv.tsum_eq g
  have hcomm :
      (∑' p : ℕ × Fin k, g (hequiv p)) =
        ∑ j : Fin k, ∑' n : ℕ, g (n * k + j.1) := by
    have hswap : Summable (fun p : Fin k × ℕ ↦ g (hequiv p.swap)) :=
      (Equiv.prodComm (Fin k) ℕ).summable_iff.mpr hsum_prod
    have htsum_swap : (∑' p : ℕ × Fin k, g (hequiv p)) =
        ∑' p : Fin k × ℕ, g (hequiv p.swap) :=
      ((Equiv.prodComm (Fin k) ℕ).tsum_eq (fun p : ℕ × Fin k ↦ g (hequiv p))).symm
    rw [htsum_swap, hswap.tsum_prod' (fun j ↦ hswap.prod_factor j), tsum_fintype]
    refine Finset.sum_congr rfl fun j _ ↦ tsum_congr fun n ↦ ?_
    rfl
  rw [genHypergeomSeries_def, ← hprod, hcomm, Finset.sum_range]
  rfl

/-- Residue-class partition of the real generalized hypergeometric series:
$\sum_{j=0}^{k-1} {}_p^k F_q^j(\alpha, \beta; x) = {}_p F_q(\alpha, \beta; x)$. -/
theorem sum_kHypercatNorm {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ)
    {k : ℕ} (hk : 1 ≤ k) (x : ℝ)
    (hsum : Summable (fun n : ℕ ↦ x ^ n / hypergeomRho α β n)) :
    ∑ j ∈ Finset.range k, kHypercatNorm α β k j x = genHypergeomReal α β x := by
  have hsumC : Summable (fun n : ℕ ↦ (x : ℂ) ^ n / (hypergeomRho α β n : ℂ)) := by
    have h1 := Complex.summable_ofReal.mpr hsum
    simpa using h1
  have hC := sum_kHypercatSeries α β hk (x : ℂ) hsumC
  have hre := congrArg Complex.re hC
  simpa [kHypercatSeries_ofReal, genHypergeomSeries_ofReal] using hre

/-! ### 2. Circulant Gram Matrix and DFT Diagonalization -/

/-- Circulant Gram matrix $G_{j l} = \langle z e^{2\pi i j / k}; \alpha, \beta \mid
z e^{2\pi i l / k}; \alpha, \beta \rangle$ of rotated hypergeometric coherent states. -/
def hypercatGramMatrix {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (k : ℕ) (z : ℂ) :
    Matrix (Fin k) (Fin k) ℂ :=
  fun j l ↦
    ⟪hypergeomCoherentState α β (z * Complex.exp (2 * Real.pi * Complex.I * j / k)),
      hypergeomCoherentState α β (z * Complex.exp (2 * Real.pi * Complex.I * l / k))⟫_ℂ

/-- Unfolding identity for `hypercatGramMatrix`. -/
theorem hypercatGramMatrix_def {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ)
    (k : ℕ) (z : ℂ) (j l : Fin k) :
    hypercatGramMatrix α β k z j l =
      ⟪hypergeomCoherentState α β (z * Complex.exp (2 * Real.pi * Complex.I * j / k)),
        hypergeomCoherentState α β (z * Complex.exp (2 * Real.pi * Complex.I * l / k))⟫_ℂ := rfl

private lemma norm_rotated_eq {k : ℕ} (z : ℂ) (j : ℕ) :
    ‖z * Complex.exp (2 * Real.pi * Complex.I * j / k)‖ = ‖z‖ := by
  have hexp : Complex.exp (2 * Real.pi * Complex.I * j / k) =
      Complex.exp (((2 * Real.pi * j / k : ℝ) : ℂ) * Complex.I) := by
    congr 1
    push_cast
    ring
  rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma conj_rotated_mul_rotated {k : ℕ} (z : ℂ) (j l : ℕ) :
    starRingEnd ℂ (z * Complex.exp (2 * Real.pi * Complex.I * j / k)) *
        (z * Complex.exp (2 * Real.pi * Complex.I * l / k)) =
      ((‖z‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((l : ℤ) - (j : ℤ)) / k) := by
  have hconj :
      starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * j / k)) =
        Complex.exp (-2 * Real.pi * Complex.I * j / k) := by
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      Complex.conj_natCast]
    ring
  calc
    starRingEnd ℂ (z * Complex.exp (2 * Real.pi * Complex.I * j / k)) *
        (z * Complex.exp (2 * Real.pi * Complex.I * l / k)) =
      (starRingEnd ℂ z * z) *
        (starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * j / k)) *
          Complex.exp (2 * Real.pi * Complex.I * l / k)) := by
      simp only [map_mul]
      ring
    _ = ((‖z‖ ^ 2 : ℝ) : ℂ) *
        (Complex.exp (-2 * Real.pi * Complex.I * j / k) *
          Complex.exp (2 * Real.pi * Complex.I * l / k)) := by
      rw [Complex.conj_mul', ← Complex.ofReal_pow, hconj]
    _ = ((‖z‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((l : ℤ) - (j : ℤ)) / k) := by
      rw [← Complex.exp_add]
      congr 2
      push_cast
      ring

private lemma fin_sub_modEq_int {k : ℕ} (l m : Fin k) :
    ((l - m : Fin k).1 : ℤ) ≡ ((l.1 : ℤ) - (m.1 : ℤ)) [ZMOD (k : ℤ)] := by
  have hk0 : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) l.2
  rw [Fin.sub_def]
  change (((k - m.1 + l.1) % k : ℕ) : ℤ) ≡ ((l.1 : ℤ) - (m.1 : ℤ)) [ZMOD (k : ℤ)]
  rw [Int.ModEq, Int.natCast_emod, Int.emod_emod]
  have hsum : ((k - m.1 + l.1 : ℕ) : ℤ) = (l.1 : ℤ) - (m.1 : ℤ) + (k : ℤ) * 1 := by
    have hm : m.1 ≤ k := m.2.le
    omega
  rw [hsum, Int.add_mul_emod_self_left]

private lemma exp_fin_sub_eq {k : ℕ} (c : ℤ) (l m : Fin k) :
    Complex.exp (2 * Real.pi * Complex.I * (c : ℂ) * ((l.1 : ℤ) - (m.1 : ℤ)) / k) =
      Complex.exp (2 * Real.pi * Complex.I * (c : ℂ) * ((l - m : Fin k).1 : ℕ) / k) := by
  have hk0 : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) l.2
  obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp (fin_sub_modEq_int l m).symm
  have hq' : ((l.1 : ℤ) - (m.1 : ℤ)) = ((l - m : Fin k).1 : ℤ) - (k : ℤ) * q := by
    linarith
  have hqC : ((l.1 : ℂ) - (m.1 : ℂ)) = ((l - m : Fin k).1 : ℂ) - (k : ℂ) * (q : ℂ) := by
    exact_mod_cast hq'
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨c * (-q), ?_⟩
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk0.ne'
  push_cast
  rw [hqC]
  field_simp
  ring

/-- Circulant evaluation of the Gram matrix entry:
$G_{j l} = {}_p F_q(\alpha, \beta; |z|^2 e^{2\pi i (l - j)/k}) / {}_p F_q(\alpha, \beta; |z|^2)$.
-/
theorem hypercatGramMatrix_apply {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ m, 0 < β m) {k : ℕ} {z : ℂ}
    (hsum : Summable (fun n : ℕ ↦ (‖z‖ ^ 2) ^ n / hypergeomRho α β n)) (j l : Fin k) :
    hypercatGramMatrix α β k z j l =
      genHypergeomSeries α β
          (((‖z‖ ^ 2 : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((l.1 : ℤ) - (j.1 : ℤ)) / k)) /
        (genHypergeomReal α β (‖z‖ ^ 2) : ℂ) := by
  have hzj : Summable (fun n : ℕ ↦
      (‖z * Complex.exp (2 * Real.pi * Complex.I * j.1 / k)‖ ^ 2) ^ n / hypergeomRho α β n) := by
    simpa only [norm_rotated_eq] using hsum
  have hzl : Summable (fun n : ℕ ↦
      (‖z * Complex.exp (2 * Real.pi * Complex.I * l.1 / k)‖ ^ 2) ^ n / hypergeomRho α β n) := by
    simpa only [norm_rotated_eq] using hsum
  rw [hypercatGramMatrix_def, inner_hypergeomCoherentState hα hβ hzj hzl,
    norm_rotated_eq, norm_rotated_eq, conj_rotated_mul_rotated]
  have hF_nonneg : 0 ≤ genHypergeomReal α β (‖z‖ ^ 2) :=
    (genHypergeomReal_pos (sq_nonneg _) hα hβ hsum).le
  rw [Real.sqrt_mul_self hF_nonneg]

/-- Circulant dependence of `hypercatGramMatrix`: $G_{j l}$ depends only on $(l - j) \bmod k$. -/
theorem hypercatGramMatrix_circulant {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ m, 0 < β m) {k : ℕ} {z : ℂ}
    (hsum : Summable (fun n : ℕ ↦ (‖z‖ ^ 2) ^ n / hypergeomRho α β n)) (j l : Fin k) :
    hypercatGramMatrix α β k z j l =
      genHypergeomSeries α β
          (((‖z‖ ^ 2 : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((l - j : Fin k).1 : ℕ) / k)) /
        (genHypergeomReal α β (‖z‖ ^ 2) : ℂ) := by
  rw [hypercatGramMatrix_apply hα hβ hsum]
  have h1 := exp_fin_sub_eq 1 l j
  simp only [Int.cast_one, mul_one] at h1
  rw [h1]

/-- Discrete Fourier transform (DFT) basis vector
$v_j(l) = \exp(-2\pi i j l / k)$ for $j, l \in \mathrm{Fin}\,k$. -/
def dftVector (k : ℕ) (j : Fin k) : Fin k → ℂ :=
  fun l ↦ Complex.exp (-2 * Real.pi * Complex.I * j.1 * l.1 / k)

/-- Unfolding identity for `dftVector`. -/
theorem dftVector_def (k : ℕ) (j l : Fin k) :
    dftVector k j l = Complex.exp (-2 * Real.pi * Complex.I * j.1 * l.1 / k) := rfl

/-- Eigenvalue formula $\lambda_j = k\, \frac{{}_p^k F_q^j(\alpha, \beta; |z|^2)}
{{}_p F_q(\alpha, \beta; |z|^2)}$ for the circulant Gram matrix on the DFT eigenvector
$l \mapsto \exp(-2 \pi i j l / k)$. -/
theorem hypercatGramMatrix_mulVec_dft {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ m, 0 < β m) {k : ℕ} (hk : 1 ≤ k) {z : ℂ}
    (hsum : Summable (fun n : ℕ ↦ (‖z‖ ^ 2) ^ n / hypergeomRho α β n)) (j : Fin k) :
    (hypercatGramMatrix α β k z).mulVec (dftVector k j) =
      ((k : ℂ) * (kHypercatNorm α β k j.1 (‖z‖ ^ 2) : ℂ) /
          (genHypergeomReal α β (‖z‖ ^ 2) : ℂ)) •
        dftVector k j := by
  ext m
  rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, dftVector_def]
  have hterm : ∀ l : Fin k,
      hypercatGramMatrix α β k z m l * dftVector k j l =
        (genHypergeomReal α β (‖z‖ ^ 2) : ℂ)⁻¹ *
          (dftVector k j m *
            (Complex.exp (-2 * Real.pi * Complex.I * j.1 * ((l.1 : ℤ) - (m.1 : ℤ)) / k) *
              genHypergeomSeries α β
                (((‖z‖ ^ 2 : ℝ) : ℂ) *
                  Complex.exp (2 * Real.pi * Complex.I * ((l.1 : ℤ) - (m.1 : ℤ)) / k)))) := by
    intro l
    rw [hypercatGramMatrix_apply hα hβ hsum m l, dftVector_def, dftVector_def, div_eq_inv_mul]
    have hexp :
        Complex.exp (-2 * Real.pi * Complex.I * j.1 * l.1 / k) =
          Complex.exp (-2 * Real.pi * Complex.I * j.1 * m.1 / k) *
            Complex.exp (-2 * Real.pi * Complex.I * j.1 * ((l.1 : ℤ) - (m.1 : ℤ)) / k) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hshift :
      (∑ l : Fin k,
          Complex.exp (-2 * Real.pi * Complex.I * j.1 * ((l.1 : ℤ) - (m.1 : ℤ)) / k) *
            genHypergeomSeries α β
              (((‖z‖ ^ 2 : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * ((l.1 : ℤ) - (m.1 : ℤ)) / k))) =
        ∑ r : Fin k,
          Complex.exp (-2 * Real.pi * Complex.I * j.1 * r.1 / k) *
            genHypergeomSeries α β
              (((‖z‖ ^ 2 : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * r.1 / k)) := by
    have hbij :
        (∑ l : Fin k,
            Complex.exp (-2 * Real.pi * Complex.I * j.1 * ((l.1 : ℤ) - (m.1 : ℤ)) / k) *
              genHypergeomSeries α β
                (((‖z‖ ^ 2 : ℝ) : ℂ) *
                  Complex.exp (2 * Real.pi * Complex.I * ((l.1 : ℤ) - (m.1 : ℤ)) / k))) =
          ∑ l : Fin k,
            Complex.exp (-2 * Real.pi * Complex.I * j.1 * (l - m : Fin k).1 / k) *
              genHypergeomSeries α β
                (((‖z‖ ^ 2 : ℝ) : ℂ) *
                  Complex.exp (2 * Real.pi * Complex.I * (l - m : Fin k).1 / k)) := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have h1 := exp_fin_sub_eq (-(j.1 : ℤ)) l m
      have h2 := exp_fin_sub_eq 1 l m
      have h1' :
          Complex.exp (-2 * Real.pi * Complex.I * j.1 * ((l.1 : ℤ) - (m.1 : ℤ)) / k) =
            Complex.exp (-2 * Real.pi * Complex.I * j.1 * (l - m : Fin k).1 / k) := by
        simpa [mul_assoc, neg_mul] using h1
      have h2' :
          Complex.exp (2 * Real.pi * Complex.I * ((l.1 : ℤ) - (m.1 : ℤ)) / k) =
            Complex.exp (2 * Real.pi * Complex.I * (l - m : Fin k).1 / k) := by
        simpa using h2
      rw [h1', h2']
    rw [hbij]
    refine Fintype.sum_bijective (fun l : Fin k ↦ l - m) ?_
      (fun l : Fin k ↦
        Complex.exp (-2 * Real.pi * Complex.I * j.1 * (l - m : Fin k).1 / k) *
          genHypergeomSeries α β
            (((‖z‖ ^ 2 : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (l - m : Fin k).1 / k)))
      (fun r : Fin k ↦
        Complex.exp (-2 * Real.pi * Complex.I * j.1 * r.1 / k) *
          genHypergeomSeries α β
            (((‖z‖ ^ 2 : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * r.1 / k))) ?_
    · have hne : NeZero k := ⟨by omega⟩
      have hinv : Function.LeftInverse (fun l : Fin k ↦ l + m) (fun l : Fin k ↦ l - m) ∧
          Function.RightInverse (fun l : Fin k ↦ l + m) (fun l : Fin k ↦ l - m) := by
        constructor
        · intro x; exact sub_add_cancel x m
        · intro x; exact add_sub_cancel_right x m
      exact ⟨Function.LeftInverse.injective hinv.1, Function.RightInverse.surjective hinv.2⟩
    · intro l; rfl
  rw [hshift]
  have hsum_series : ∀ r : Fin k,
      Summable (fun n : ℕ ↦
        Complex.exp (-2 * Real.pi * Complex.I * j.1 * r.1 / k) *
          ((((‖z‖ ^ 2 : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * r.1 / k)) ^ n /
            (hypergeomRho α β n : ℂ))) := by
    intro r
    refine Summable.mul_left _ ?_
    have hrot_norm :
        ‖((‖z‖ ^ 2 : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * r.1 / k)‖ = ‖z‖ ^ 2 := by
      have hexp : Complex.exp (2 * Real.pi * Complex.I * r.1 / k) =
          Complex.exp (((2 * Real.pi * r.1 / k : ℝ) : ℂ) * Complex.I) := by
        congr 1; push_cast; ring
      rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (sq_nonneg _)]
    refine Summable.of_norm_bounded hsum fun n ↦ ?_
    rw [norm_div, norm_pow, hrot_norm, Complex.norm_real,
      Real.norm_of_nonneg (hypergeomRho_pos hα hβ n).le]
  have hswap :
      (∑ r : Fin k,
          Complex.exp (-2 * Real.pi * Complex.I * j.1 * r.1 / k) *
            genHypergeomSeries α β
              (((‖z‖ ^ 2 : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * r.1 / k))) =
        ∑' n : ℕ,
          ∑ r : Fin k,
            Complex.exp (-2 * Real.pi * Complex.I * j.1 * r.1 / k) *
              ((((‖z‖ ^ 2 : ℝ) : ℂ) *
                  Complex.exp (2 * Real.pi * Complex.I * r.1 / k)) ^ n /
                (hypergeomRho α β n : ℂ)) := by
    simp only [genHypergeomSeries_def, ← tsum_mul_left]
    exact (Summable.tsum_finsetSum (fun r _ ↦ hsum_series r)).symm
  rw [hswap]
  have hinner_sum : ∀ n : ℕ,
      (∑ r : Fin k,
          Complex.exp (-2 * Real.pi * Complex.I * j.1 * r.1 / k) *
            ((((‖z‖ ^ 2 : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * r.1 / k)) ^ n /
              (hypergeomRho α β n : ℂ))) =
        (if n % k = j.1 % k then (k : ℂ) else 0) *
          (((‖z‖ ^ 2 : ℝ) : ℂ) ^ n / (hypergeomRho α β n : ℂ)) := by
    intro n
    have hterm_r : ∀ r : Fin k,
        Complex.exp (-2 * Real.pi * Complex.I * j.1 * r.1 / k) *
            ((((‖z‖ ^ 2 : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * r.1 / k)) ^ n /
              (hypergeomRho α β n : ℂ)) =
          (Complex.exp (-2 * Real.pi * Complex.I * j.1 * r.1 / k) *
              Complex.exp (2 * Real.pi * Complex.I * n * r.1 / k)) *
            (((‖z‖ ^ 2 : ℝ) : ℂ) ^ n / (hypergeomRho α β n : ℂ)) := by
      intro r
      rw [mul_pow, ← Complex.exp_nat_mul]
      have hexp : (n : ℂ) * (2 * Real.pi * Complex.I * r.1 / k) =
          2 * Real.pi * Complex.I * n * r.1 / k := by ring
      rw [hexp]
      ring
    simp_rw [hterm_r, ← Finset.sum_mul]
    rw [Fin.sum_univ_eq_sum_range
      (fun l : ℕ ↦ Complex.exp (-2 * Real.pi * Complex.I * j.1 * l / k) *
        Complex.exp (2 * Real.pi * Complex.I * n * l / k)),
      sum_exp_neg_mul_exp_eq hk n j.1]
  simp_rw [hinner_sum]
  have htsum_filter :
      (∑' n : ℕ,
          (if n % k = j.1 % k then (k : ℂ) else 0) *
            (((‖z‖ ^ 2 : ℝ) : ℂ) ^ n / (hypergeomRho α β n : ℂ))) =
        (k : ℂ) * (kHypercatNorm α β k j.1 (‖z‖ ^ 2) : ℂ) := by
    have hne : NeZero k := ⟨by omega⟩
    let hequiv : ℕ × Fin k ≃ ℕ := (Nat.divModEquiv k).symm
    let G : ℕ → ℂ := fun n ↦
      (if n % k = j.1 % k then (k : ℂ) else 0) *
        (((‖z‖ ^ 2 : ℝ) : ℂ) ^ n / (hypergeomRho α β n : ℂ))
    have hG_sum : Summable G := by
      have hbd : Summable (fun n : ℕ ↦ (k : ℝ) * ((‖z‖ ^ 2) ^ n / hypergeomRho α β n)) :=
        hsum.mul_left (k : ℝ)
      refine Summable.of_norm_bounded hbd fun n ↦ ?_
      dsimp only [G]
      rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (hypergeomRho_pos hα hβ n).le]
      split_ifs
      · simp
      · have hnonneg : 0 ≤ (k : ℝ) * ((‖z‖ ^ 2) ^ n / hypergeomRho α β n) :=
          mul_nonneg (Nat.cast_nonneg k)
            (div_nonneg (pow_nonneg (sq_nonneg _) _) (hypergeomRho_pos hα hβ n).le)
        simpa using hnonneg
    have hprod : (∑' p : ℕ × Fin k, G (hequiv p)) = ∑' n : ℕ, G n := hequiv.tsum_eq G
    have hsum_prod : Summable (fun p : ℕ × Fin k ↦ G (hequiv p)) :=
      (hequiv.summable_iff).mpr hG_sum
    have hswap_prod : Summable (fun p : Fin k × ℕ ↦ G (hequiv p.swap)) :=
      (Equiv.prodComm (Fin k) ℕ).summable_iff.mpr hsum_prod
    have htsum_swap : (∑' p : ℕ × Fin k, G (hequiv p)) =
        ∑' p : Fin k × ℕ, G (hequiv p.swap) :=
      ((Equiv.prodComm (Fin k) ℕ).tsum_eq (fun p : ℕ × Fin k ↦ G (hequiv p))).symm
    have hsplit : (∑' n : ℕ, G n) = ∑ r : Fin k, ∑' n : ℕ, G (n * k + r.1) := by
      rw [← hprod, htsum_swap, hswap_prod.tsum_prod' (fun r ↦ hswap_prod.prod_factor r),
        tsum_fintype]
      refine Finset.sum_congr rfl fun r _ ↦ tsum_congr fun n ↦ ?_
      rfl
    change ∑' n : ℕ, G n = _
    rw [hsplit, Finset.sum_eq_single j]
    · have hG_j : ∀ n : ℕ, G (n * k + j.1) =
          (k : ℂ) * (((‖z‖ ^ 2 : ℝ) : ℂ) ^ (n * k + j.1) /
            (hypergeomRho α β (n * k + j.1) : ℂ)) := by
        intro n
        dsimp only [G]
        have hmod : (n * k + j.1) % k = j.1 % k := by
          rw [add_comm, Nat.add_mul_mod_self_right]
        simp [hmod]
      simp_rw [hG_j, tsum_mul_left, ← kHypercatSeries_def, kHypercatSeries_ofReal]
    · intro r _ hrj
      have hG_r : ∀ n : ℕ, G (n * k + r.1) = 0 := by
        intro n
        dsimp only [G]
        have hmod : (n * k + r.1) % k ≠ j.1 % k := by
          rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.2,
            Nat.mod_eq_of_lt j.2]
          exact fun h ↦ hrj (Fin.ext h)
        split_ifs with heq
        · exact False.elim (hmod heq)
        · exact zero_mul _
      simp only [hG_r, tsum_zero]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  rw [htsum_filter, dftVector_def]
  ring

/-! ### 3. $k$-Hypercat States and Proposition 2 -/

private lemma norm_sq_nonlinearKCat_coord (f : ℕ → ℂ) (k j : ℕ) (z : ℂ) (m : ℕ)
    (hN : 0 ≤ nonlinearKCatNorm f k j ‖z‖) :
    ‖if 1 ≤ k ∧ j < k ∧ m % k = j then
        ((Real.sqrt (nonlinearKCatNorm f k j ‖z‖))⁻¹ : ℂ) *
          (z ^ m / ((Real.sqrt m.factorial : ℂ) * deformedFactorial f m))
      else 0‖ ^ 2 =
      if 1 ≤ k ∧ j < k ∧ m % k = j then
        (nonlinearKCatNorm f k j ‖z‖)⁻¹ *
          (‖z‖ ^ (2 * m) / ((m.factorial : ℝ) * ‖deformedFactorial f m‖ ^ 2))
      else 0 := by
  split_ifs with h
  · simp only [norm_mul, norm_inv, Complex.norm_real, norm_div, norm_pow,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, div_pow, Real.sq_sqrt hN,
      Real.sq_sqrt (Nat.cast_nonneg _), pow_mul']
  · simp

lemma memℓp_nonlinearKCat {f : ℕ → ℂ} {k j : ℕ} (hk : 1 ≤ k) (hjk : j < k) {z : ℂ}
    (hsum : Summable (fun n : ℕ ↦
      ‖z‖ ^ (2 * (n * k + j)) /
        (((n * k + j).factorial : ℝ) * ‖deformedFactorial f (n * k + j)‖ ^ 2)))
    (hN : 0 ≤ nonlinearKCatNorm f k j ‖z‖) :
    Memℓp (fun m : ℕ ↦
      if 1 ≤ k ∧ j < k ∧ m % k = j then
        ((Real.sqrt (nonlinearKCatNorm f k j ‖z‖))⁻¹ : ℂ) *
          (z ^ m / ((Real.sqrt m.factorial : ℂ) * deformedFactorial f m))
      else 0) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_sq_nonlinearKCat_coord f k j z _ hN]
  have hsub : Summable (fun n : ℕ ↦
      (nonlinearKCatNorm f k j ‖z‖)⁻¹ *
        (‖z‖ ^ (2 * (n * k + j)) /
          (((n * k + j).factorial : ℝ) * ‖deformedFactorial f (n * k + j)‖ ^ 2))) :=
    hsum.mul_left _
  have hcomp : Summable ((fun m : ℕ ↦
      if 1 ≤ k ∧ j < k ∧ m % k = j then
        (nonlinearKCatNorm f k j ‖z‖)⁻¹ *
          (‖z‖ ^ (2 * m) / ((m.factorial : ℝ) * ‖deformedFactorial f m‖ ^ 2))
      else 0) ∘ (fun n : ℕ ↦ n * k + j)) := by
    refine hsub.congr fun n ↦ ?_
    have hmod : (n * k + j) % k = j := by
      rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hjk]
    simp [hk, hjk, hmod]
  rw [← (Function.Injective.summable_iff (divMod_inj hk j) ?_)]
  · exact hcomp
  · intro m hm
    by_contra hcon
    push Not at hcon
    have hm_ne : ¬ (1 ≤ k ∧ j < k ∧ m % k = j) := by
      rintro ⟨_, _, hmod⟩
      refine hm ⟨m / k, ?_⟩
      calc
        m / k * k + j = k * (m / k) + m % k := by rw [mul_comm, hmod]
        _ = m := Nat.div_add_mod m k
    exact hcon (ite_eq_right_iff.mpr fun h ↦ False.elim (hm_ne h))

/-- General nonlinear $f$-oscillator $k$-cat state
$|z; f; k, j\rangle = \mathcal{N}_{f,k,j}(|z|)^{-1/2} \sum_{n=0}^\infty
\frac{z^{nk+j}}{\sqrt{(nk+j)!}\,f(nk+j)!}|nk+j\rangle$, returning `0` when $k = 0$, $k \le j$,
or the normalization series diverges. -/
def nonlinearKCat (f : ℕ → ℂ) (k j : ℕ) (z : ℂ) : BosonicFockSpace := by
  classical
  exact if h : 1 ≤ k ∧ j < k ∧
      Summable (fun n : ℕ ↦ ‖z‖ ^ (2 * (n * k + j)) /
        (((n * k + j).factorial : ℝ) * ‖deformedFactorial f (n * k + j)‖ ^ 2)) ∧
      (∀ m, 1 ≤ m → f m ≠ 0) ∧ (z ≠ 0 ∨ j = 0) then
    ⟨fun m ↦
      if 1 ≤ k ∧ j < k ∧ m % k = j then
        ((Real.sqrt (nonlinearKCatNorm f k j ‖z‖))⁻¹ : ℂ) *
          (z ^ m / ((Real.sqrt m.factorial : ℂ) * deformedFactorial f m))
      else 0,
      memℓp_nonlinearKCat h.1 h.2.1 h.2.2.1 (tsum_nonneg fun n ↦ by positivity)⟩
  else 0

/-- Unfolding identity for `nonlinearKCat`. -/
theorem nonlinearKCat_def (f : ℕ → ℂ) (k j : ℕ) (z : ℂ) :
    nonlinearKCat f k j z = by
      classical
      exact if h : 1 ≤ k ∧ j < k ∧
          Summable (fun n : ℕ ↦ ‖z‖ ^ (2 * (n * k + j)) /
            (((n * k + j).factorial : ℝ) * ‖deformedFactorial f (n * k + j)‖ ^ 2)) ∧
          (∀ m, 1 ≤ m → f m ≠ 0) ∧ (z ≠ 0 ∨ j = 0) then
        ⟨fun m ↦
          if 1 ≤ k ∧ j < k ∧ m % k = j then
            ((Real.sqrt (nonlinearKCatNorm f k j ‖z‖))⁻¹ : ℂ) *
              (z ^ m / ((Real.sqrt m.factorial : ℂ) * deformedFactorial f m))
          else 0,
          memℓp_nonlinearKCat h.1 h.2.1 h.2.2.1 (tsum_nonneg fun n ↦ by positivity)⟩
      else 0 := by
  classical
  rfl

/-- Coordinate formula for `nonlinearKCat` on its domain of definition. -/
@[grind =]
theorem nonlinearKCat_apply {f : ℕ → ℂ} {k j : ℕ} (hk : 1 ≤ k) (hjk : j < k) {z : ℂ}
    (hf : ∀ m, 1 ≤ m → f m ≠ 0) (hz : z ≠ 0 ∨ j = 0)
    (hsum : Summable (fun n : ℕ ↦ ‖z‖ ^ (2 * (n * k + j)) /
      (((n * k + j).factorial : ℝ) * ‖deformedFactorial f (n * k + j)‖ ^ 2))) (m : ℕ) :
    nonlinearKCat f k j z m =
      if m % k = j then
        ((Real.sqrt (nonlinearKCatNorm f k j ‖z‖))⁻¹ : ℂ) *
          (z ^ m / ((Real.sqrt m.factorial : ℂ) * deformedFactorial f m))
      else 0 := by
  classical
  have hcond : 1 ≤ k ∧ j < k ∧
      Summable (fun n : ℕ ↦ ‖z‖ ^ (2 * (n * k + j)) /
        (((n * k + j).factorial : ℝ) * ‖deformedFactorial f (n * k + j)‖ ^ 2)) ∧
      (∀ m, 1 ≤ m → f m ≠ 0) ∧ (z ≠ 0 ∨ j = 0) :=
    ⟨hk, hjk, hsum, hf, hz⟩
  rw [nonlinearKCat, dite_eq_left hcond]
  simp [hk, hjk]

/-- Generalized hypergeometric $k$-cat state
$|z; \alpha, \beta; k, j\rangle = {}_p^k F_q^j(\alpha, \beta; |z|^2)^{-1/2} \sum_{n=0}^\infty
\frac{z^{nk+j}}{\sqrt{{}_p\rho_q(nk+j)}}|nk+j\rangle$. -/
def kHypercat {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (k j : ℕ) (z : ℂ) : BosonicFockSpace :=
  nonlinearKCat (fun m ↦ (hypergeomDeformation α β m : ℂ)) k j z

/-- Unfolding identity for `kHypercat`. -/
theorem kHypercat_def {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (k j : ℕ) (z : ℂ) :
    kHypercat α β k j z =
      nonlinearKCat (fun m ↦ (hypergeomDeformation α β m : ℂ)) k j z := rfl

private lemma hypergeomRho_eq_nonlinear_den {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) (z : ℂ) (m : ℕ) :
    ‖z‖ ^ (2 * m) /
        ((m.factorial : ℝ) *
          ‖deformedFactorial (fun l ↦ (hypergeomDeformation α β l : ℂ)) m‖ ^ 2) =
      (‖z‖ ^ 2) ^ m / hypergeomRho α β m := by
  rw [pow_mul, hypergeomRho_eq_factorial_mul_deformedFactorial_sq hα hβ m]

private lemma kHypercatNorm_eq_nonlinearKCatNorm {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) (k j : ℕ) (z : ℂ) :
    nonlinearKCatNorm (fun l ↦ (hypergeomDeformation α β l : ℂ)) k j ‖z‖ =
      kHypercatNorm α β k j (‖z‖ ^ 2) := by
  rw [nonlinearKCatNorm, kHypercatNorm]
  congr 1 with n
  exact hypergeomRho_eq_nonlinear_den hα hβ z (n * k + j)

private lemma sqrt_hypergeomRho_eq_mul_deformedFactorial' {p q : ℕ}
    {α : Fin p → ℝ} {β : Fin q → ℝ} (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) (m : ℕ) :
    (Real.sqrt (hypergeomRho α β m) : ℂ) =
      (Real.sqrt m.factorial : ℂ) *
        deformedFactorial (fun l ↦ (hypergeomDeformation α β l : ℂ)) m := by
  have hprod_nonneg : 0 ≤ ∏ l ∈ Finset.Icc 1 m, hypergeomDeformation α β l :=
    Finset.prod_nonneg fun l _ ↦ (hypergeomDeformation_pos hα hβ l).le
  have hdf : deformedFactorial (fun l ↦ (hypergeomDeformation α β l : ℂ)) m =
      ((∏ l ∈ Finset.Icc 1 m, hypergeomDeformation α β l : ℝ) : ℂ) := by
    rw [deformedFactorial_def]
    simp
  rw [hypergeomRho_eq_factorial_mul_deformedFactorial_sq hα hβ m, hdf, Complex.norm_real,
    Real.norm_of_nonneg hprod_nonneg, Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_sq hprod_nonneg, Complex.ofReal_mul]

/-- Explicit coordinate formula for `kHypercat` on its convergence domain. -/
@[grind =]
theorem kHypercat_apply {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) {k j : ℕ} (hk : 1 ≤ k) (hjk : j < k) {z : ℂ}
    (hz : z ≠ 0 ∨ j = 0)
    (hsum : Summable (fun n : ℕ ↦ (‖z‖ ^ 2) ^ (n * k + j) / hypergeomRho α β (n * k + j)))
    (m : ℕ) :
    kHypercat α β k j z m =
      if m % k = j then
        ((Real.sqrt (kHypercatNorm α β k j (‖z‖ ^ 2)))⁻¹ : ℂ) *
          (z ^ m / (Real.sqrt (hypergeomRho α β m) : ℂ))
      else 0 := by
  have hsum' : Summable (fun n : ℕ ↦ ‖z‖ ^ (2 * (n * k + j)) /
      (((n * k + j).factorial : ℝ) *
        ‖deformedFactorial (fun l ↦ (hypergeomDeformation α β l : ℂ)) (n * k + j)‖ ^ 2)) := by
    refine hsum.congr fun n ↦ ?_
    exact (hypergeomRho_eq_nonlinear_den hα hβ z (n * k + j)).symm
  have hf : ∀ l, 1 ≤ l → (hypergeomDeformation α β l : ℂ) ≠ 0 :=
    fun l _ ↦ Complex.ofReal_ne_zero.mpr (hypergeomDeformation_ne_zero hα hβ l)
  rw [kHypercat_def, nonlinearKCat_apply hk hjk hf hz hsum' m,
    kHypercatNorm_eq_nonlinearKCatNorm hα hβ k j z,
    sqrt_hypergeomRho_eq_mul_deformedFactorial' hα hβ m]

/-- At $k = 1, j = 0$, the $k$-hypercat $|z; \alpha, \beta; 1, 0\rangle$ coincides with the
hypergeometric coherent state $|z; \alpha, \beta\rangle$. -/
@[simp]
theorem kHypercat_one_zero {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) {z : ℂ}
    (hsum : Summable (fun n : ℕ ↦ (‖z‖ ^ 2) ^ n / hypergeomRho α β n)) :
    kHypercat α β 1 0 z = hypergeomCoherentState α β z := by
  ext m
  have hsum1 : Summable (fun n : ℕ ↦
      (‖z‖ ^ 2) ^ (n * 1 + 0) / hypergeomRho α β (n * 1 + 0)) := by
    simpa using hsum
  rw [kHypercat_apply hα hβ le_rfl Nat.zero_lt_one (Or.inr rfl) hsum1 m,
    hypergeomCoherentState_apply hα hβ hsum m]
  simp [Nat.mod_one, kHypercatNorm_one_zero]

/-- Discrete circle superposition formula for general nonlinear $f$-oscillators:
$|z; f; k, j\rangle = \frac{1}{k}\sqrt{\frac{\mathcal{N}_f(|z|)}{\mathcal{N}_{f,k,j}(|z|)}}
\sum_{l=0}^{k-1} e^{-2\pi i j l / k} |z e^{2\pi i l / k}; f\rangle$. -/
theorem nonlinearKCat_eq_dft_superposition {f : ℕ → ℂ} {k j : ℕ} (hk : 1 ≤ k) (hjk : j < k)
    {z : ℂ} (hf : ∀ m, 1 ≤ m → f m ≠ 0) (hz : z ≠ 0 ∨ j = 0)
    (hsum : Summable (fun n : ℕ ↦
      ‖z‖ ^ (2 * n) / ((n.factorial : ℝ) * ‖deformedFactorial f n‖ ^ 2))) :
    nonlinearKCat f k j z =
      ((1 / (k : ℂ)) *
          (Real.sqrt (nonlinearCoherentNorm f ‖z‖ / nonlinearKCatNorm f k j ‖z‖) : ℂ)) •
        ∑ l ∈ Finset.range k,
          Complex.exp (-2 * Real.pi * Complex.I * j * l / k) •
            nonlinearCoherentState f (z * Complex.exp (2 * Real.pi * Complex.I * l / k)) := by
  have hsub : Summable (fun n : ℕ ↦ ‖z‖ ^ (2 * (n * k + j)) /
      (((n * k + j).factorial : ℝ) * ‖deformedFactorial f (n * k + j)‖ ^ 2)) :=
    hsum.comp_injective (divMod_inj hk j)
  have hN_pos : 0 < nonlinearCoherentNorm f ‖z‖ := nonlinearCoherentNorm_pos hsum
  have hK_pos : 0 < nonlinearKCatNorm f k j ‖z‖ := by
    refine nonlinearKCatNorm_pos f k j ?_ hsub hf
    rcases hz with hnz | rfl
    · exact Or.inl (norm_pos_iff.mpr hnz)
    · exact Or.inr rfl
  ext m
  rw [nonlinearKCat_apply hk hjk hf hz hsub m, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  have hsum_apply :
      (∑ l ∈ Finset.range k,
          Complex.exp (-2 * Real.pi * Complex.I * j * l / k) •
            nonlinearCoherentState f (z * Complex.exp (2 * Real.pi * Complex.I * l / k))) m =
        ∑ l ∈ Finset.range k,
          Complex.exp (-2 * Real.pi * Complex.I * j * l / k) *
            nonlinearCoherentState f (z * Complex.exp (2 * Real.pi * Complex.I * l / k)) m := by
    induction Finset.range k using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply,
        lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ih]
  rw [hsum_apply]
  have hrot : ∀ l : ℕ,
      nonlinearCoherentState f (z * Complex.exp (2 * Real.pi * Complex.I * l / k)) m =
        ((Real.sqrt (nonlinearCoherentNorm f ‖z‖))⁻¹ : ℂ) *
          (z ^ m / ((Real.sqrt m.factorial : ℂ) * deformedFactorial f m)) *
          Complex.exp (2 * Real.pi * Complex.I * m * l / k) := by
    intro l
    have hsum_l : Summable (fun n : ℕ ↦
        ‖z * Complex.exp (2 * Real.pi * Complex.I * l / k)‖ ^ (2 * n) /
          ((n.factorial : ℝ) * ‖deformedFactorial f n‖ ^ 2)) := by
      simpa only [norm_rotated_eq] using hsum
    rw [nonlinearCoherentState_apply hsum_l m, norm_rotated_eq, mul_pow,
      ← Complex.exp_nat_mul]
    have hexp : (m : ℂ) * (2 * Real.pi * Complex.I * l / k) =
        2 * Real.pi * Complex.I * m * l / k := by ring
    rw [hexp]
    ring
  simp_rw [hrot]
  have hfac :
      (∑ l ∈ Finset.range k,
          Complex.exp (-2 * Real.pi * Complex.I * j * l / k) *
            (((Real.sqrt (nonlinearCoherentNorm f ‖z‖))⁻¹ : ℂ) *
              (z ^ m / ((Real.sqrt m.factorial : ℂ) * deformedFactorial f m)) *
              Complex.exp (2 * Real.pi * Complex.I * m * l / k))) =
        ((Real.sqrt (nonlinearCoherentNorm f ‖z‖))⁻¹ : ℂ) *
            (z ^ m / ((Real.sqrt m.factorial : ℂ) * deformedFactorial f m)) *
          ∑ l ∈ Finset.range k,
            Complex.exp (-2 * Real.pi * Complex.I * j * l / k) *
              Complex.exp (2 * Real.pi * Complex.I * m * l / k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hfac, sum_exp_neg_mul_exp_eq hk m j, Nat.mod_eq_of_lt hjk]
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN_ne : (Real.sqrt (nonlinearCoherentNorm f ‖z‖) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hN_pos)
  have hK_ne : (Real.sqrt (nonlinearKCatNorm f k j ‖z‖) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hK_pos)
  have hsqrt_div :
      (Real.sqrt (nonlinearCoherentNorm f ‖z‖ / nonlinearKCatNorm f k j ‖z‖) : ℂ) =
        (Real.sqrt (nonlinearCoherentNorm f ‖z‖) : ℂ) *
          ((Real.sqrt (nonlinearKCatNorm f k j ‖z‖))⁻¹ : ℂ) := by
    rw [Real.sqrt_div hN_pos.le, Complex.ofReal_div, div_eq_mul_inv]
  rw [hsqrt_div]
  split_ifs with hmod
  · field_simp
  · simp

/-- Discrete circle superposition of every $k$-hypercat in terms of $k$ phase-rotated
hypergeometric coherent states on the circle of radius $|z|$:
$|z; \alpha, \beta; k, j\rangle = \frac{1}{k}\sqrt{\frac{{}_p F_q(\alpha, \beta; |z|^2)}
{{}_p^k F_q^j(\alpha, \beta; |z|^2)}} \sum_{l=0}^{k-1} e^{-2\pi i j l / k}
|z e^{2\pi i l / k}; \alpha, \beta\rangle$. -/
theorem kHypercat_eq_dft_superposition {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) {k j : ℕ} (hk : 1 ≤ k) (hjk : j < k) {z : ℂ}
    (hz : z ≠ 0 ∨ j = 0)
    (hsum : Summable (fun n : ℕ ↦ (‖z‖ ^ 2) ^ n / hypergeomRho α β n)) :
    kHypercat α β k j z =
      ((1 / (k : ℂ)) *
          (Real.sqrt (genHypergeomReal α β (‖z‖ ^ 2) / kHypercatNorm α β k j (‖z‖ ^ 2)) : ℂ)) •
        ∑ l ∈ Finset.range k,
          Complex.exp (-2 * Real.pi * Complex.I * j * l / k) •
            hypergeomCoherentState α β (z * Complex.exp (2 * Real.pi * Complex.I * l / k)) := by
  have hsum' : Summable (fun n : ℕ ↦ ‖z‖ ^ (2 * n) /
      ((n.factorial : ℝ) *
        ‖deformedFactorial (fun l ↦ (hypergeomDeformation α β l : ℂ)) n‖ ^ 2)) := by
    refine hsum.congr fun n ↦ ?_
    exact (hypergeomRho_eq_nonlinear_den hα hβ z n).symm
  have hf : ∀ l, 1 ≤ l → (hypergeomDeformation α β l : ℂ) ≠ 0 :=
    fun l _ ↦ Complex.ofReal_ne_zero.mpr (hypergeomDeformation_ne_zero hα hβ l)
  have h := nonlinearKCat_eq_dft_superposition hk hjk hf hz hsum'
  have hN : nonlinearCoherentNorm (fun l ↦ (hypergeomDeformation α β l : ℂ)) ‖z‖ =
      genHypergeomReal α β (‖z‖ ^ 2) := by
    rw [nonlinearCoherentNorm_def, genHypergeomReal_def]
    congr 1 with n
    exact hypergeomRho_eq_nonlinear_den hα hβ z n
  rw [kHypercat_def, h, hN, kHypercatNorm_eq_nonlinearKCatNorm hα hβ k j z]
  rfl

/-- Overlap formula between two $k$-hypercat states:
$\langle z; \alpha, \beta; k, j \mid z'; \alpha, \beta; k, l\rangle =
\delta_{j l}\, \frac{{}_p^k F_q^j(\alpha, \beta; \bar{z} z')}
{\sqrt{{}_p^k F_q^j(\alpha, \beta; |z|^2)\,{}_p^k F_q^l(\alpha, \beta; |z'|^2)}}$. -/
theorem inner_kHypercat {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ m, 0 < β m) {k j l : ℕ} (hk : 1 ≤ k) (hjk : j < k)
    (hlk : l < k) {z z' : ℂ} (hz0 : z ≠ 0 ∨ j = 0) (hz'0 : z' ≠ 0 ∨ l = 0)
    (hz : Summable (fun n : ℕ ↦ (‖z‖ ^ 2) ^ (n * k + j) / hypergeomRho α β (n * k + j)))
    (hz' : Summable (fun n : ℕ ↦ (‖z'‖ ^ 2) ^ (n * k + l) / hypergeomRho α β (n * k + l))) :
    ⟪kHypercat α β k j z, kHypercat α β k l z'⟫_ℂ =
      if j = l then
        kHypercatSeries α β k j (starRingEnd ℂ z * z') /
          (Real.sqrt (kHypercatNorm α β k j (‖z‖ ^ 2) *
            kHypercatNorm α β k l (‖z'‖ ^ 2)) : ℂ)
      else 0 := by
  rw [lp.inner_eq_tsum]
  split_ifs with hjl
  · subst hjl
    have hFz : 0 ≤ kHypercatNorm α β k j (‖z‖ ^ 2) :=
      tsum_nonneg fun n ↦
        div_nonneg (pow_nonneg (sq_nonneg _) _) (hypergeomRho_pos hα hβ _).le
    have hsqrt_mul :
        ((Real.sqrt (kHypercatNorm α β k j (‖z‖ ^ 2) *
            kHypercatNorm α β k j (‖z'‖ ^ 2)))⁻¹ : ℂ) =
          ((Real.sqrt (kHypercatNorm α β k j (‖z‖ ^ 2)))⁻¹ : ℂ) *
            ((Real.sqrt (kHypercatNorm α β k j (‖z'‖ ^ 2)))⁻¹ : ℂ) := by
      rw [Real.sqrt_mul hFz, Complex.ofReal_mul, mul_inv]
    have hne : NeZero k := ⟨by omega⟩
    let hequiv : ℕ × Fin k ≃ ℕ := (Nat.divModEquiv k).symm
    let G : ℕ → ℂ := fun m ↦ ⟪kHypercat α β k j z m, kHypercat α β k j z' m⟫_ℂ
    have hG_sum : Summable G := lp.summable_inner (kHypercat α β k j z) (kHypercat α β k j z')
    have hprod : (∑' p : ℕ × Fin k, G (hequiv p)) = ∑' m : ℕ, G m := hequiv.tsum_eq G
    have hsum_prod : Summable (fun p : ℕ × Fin k ↦ G (hequiv p)) :=
      (hequiv.summable_iff).mpr hG_sum
    have hswap_prod : Summable (fun p : Fin k × ℕ ↦ G (hequiv p.swap)) :=
      (Equiv.prodComm (Fin k) ℕ).summable_iff.mpr hsum_prod
    have htsum_swap : (∑' p : ℕ × Fin k, G (hequiv p)) =
        ∑' p : Fin k × ℕ, G (hequiv p.swap) :=
      ((Equiv.prodComm (Fin k) ℕ).tsum_eq (fun p : ℕ × Fin k ↦ G (hequiv p))).symm
    have hsplit : (∑' m : ℕ, G m) = ∑ r : Fin k, ∑' n : ℕ, G (n * k + r.1) := by
      rw [← hprod, htsum_swap, hswap_prod.tsum_prod' (fun r ↦ hswap_prod.prod_factor r),
        tsum_fintype]
      refine Finset.sum_congr rfl fun r _ ↦ tsum_congr fun n ↦ ?_
      rfl
    change ∑' m : ℕ, G m = _
    rw [hsplit, Finset.sum_eq_single ⟨j, hjk⟩]
    · have hG_j : ∀ n : ℕ,
          G (n * k + j) =
            ((Real.sqrt (kHypercatNorm α β k j (‖z‖ ^ 2) *
                kHypercatNorm α β k j (‖z'‖ ^ 2)))⁻¹ : ℂ) *
              ((starRingEnd ℂ z * z') ^ (n * k + j) /
                (hypergeomRho α β (n * k + j) : ℂ)) := by
        intro n
        dsimp only [G]
        have hmod : (n * k + j) % k = j := by
          rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hjk]
        rw [kHypercat_apply hα hβ hk hjk hz0 hz (n * k + j),
          kHypercat_apply hα hβ hk hjk hz'0 hz' (n * k + j)]
        simp only [hmod, ↓reduceIte, RCLike.inner_apply, map_mul, map_inv₀, Complex.conj_ofReal,
          map_div₀, map_pow, hsqrt_mul, mul_pow]
        have hrho : (Real.sqrt (hypergeomRho α β (n * k + j)) : ℂ) *
            (Real.sqrt (hypergeomRho α β (n * k + j)) : ℂ) =
              (hypergeomRho α β (n * k + j) : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hypergeomRho_pos hα hβ _).le]
        calc
          ((Real.sqrt (kHypercatNorm α β k j (‖z'‖ ^ 2)))⁻¹ : ℂ) *
              (z' ^ (n * k + j) / (Real.sqrt (hypergeomRho α β (n * k + j)) : ℂ)) *
              (((Real.sqrt (kHypercatNorm α β k j (‖z‖ ^ 2)))⁻¹ : ℂ) *
                ((starRingEnd ℂ z) ^ (n * k + j) /
                  (Real.sqrt (hypergeomRho α β (n * k + j)) : ℂ))) =
            (((Real.sqrt (kHypercatNorm α β k j (‖z‖ ^ 2)))⁻¹ : ℂ) *
                ((Real.sqrt (kHypercatNorm α β k j (‖z'‖ ^ 2)))⁻¹ : ℂ)) *
              (((starRingEnd ℂ z) ^ (n * k + j) * z' ^ (n * k + j)) /
                ((Real.sqrt (hypergeomRho α β (n * k + j)) : ℂ) *
                  (Real.sqrt (hypergeomRho α β (n * k + j)) : ℂ))) := by ring
          _ = _ := by rw [hrho]
      change ∑' n : ℕ, G (n * k + j) = _
      simp_rw [hG_j, tsum_mul_left, ← kHypercatSeries_def, inv_mul_eq_div]
    · intro r _ hrj
      have hG_r : ∀ n : ℕ, G (n * k + r.1) = 0 := by
        intro n
        dsimp only [G]
        have hmod : (n * k + r.1) % k ≠ j := by
          rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.2]
          exact fun h ↦ hrj (Fin.ext h)
        rw [kHypercat_apply hα hβ hk hjk hz0 hz (n * k + r.1)]
        split_ifs with heq
        · exact False.elim (hmod heq)
        · simp
      simp only [hG_r, tsum_zero]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · have hzero : ∀ m : ℕ, ⟪kHypercat α β k j z m, kHypercat α β k l z' m⟫_ℂ = 0 := by
      intro m
      rw [kHypercat_apply hα hβ hk hjk hz0 hz m, kHypercat_apply hα hβ hk hlk hz'0 hz' m]
      by_cases hmj : m % k = j
      · have hml : m % k ≠ l := by rw [hmj]; exact hjl
        simp only [hmj, ↓reduceIte, RCLike.inner_apply, map_mul, hjl, zero_mul]
      · simp only [hmj, ↓reduceIte, RCLike.inner_apply, map_zero, mul_zero]
    simp only [hzero, tsum_zero]

/-- Unit-norm normalization of every convergent $k$-hypercat $|z; \alpha, \beta; k, j\rangle$. -/
theorem norm_kHypercat {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ m, 0 < β m) {k j : ℕ} (hk : 1 ≤ k) (hjk : j < k) {z : ℂ}
    (hz0 : z ≠ 0 ∨ j = 0)
    (hsum : Summable (fun n : ℕ ↦ (‖z‖ ^ 2) ^ (n * k + j) / hypergeomRho α β (n * k + j))) :
    ‖kHypercat α β k j z‖ = 1 := by
  have hinner := inner_kHypercat hα hβ hk hjk hjk hz0 hz0 hsum hsum
  simp only [↓reduceIte, Complex.conj_mul', ← Complex.ofReal_pow, kHypercatSeries_ofReal] at hinner
  have hK_pos : 0 < kHypercatNorm α β k j (‖z‖ ^ 2) := by
    have h0 : 0 < (‖z‖ ^ 2) ^ (0 * k + j) / hypergeomRho α β (0 * k + j) := by
      refine div_pos ?_ (hypergeomRho_pos hα hβ _)
      rcases hz0 with hnz | rfl
      · exact pow_pos (sq_pos_of_pos (norm_pos_iff.mpr hnz)) _
      · simp
    exact lt_of_lt_of_le h0 (Summable.le_tsum hsum 0 fun n _ ↦
      div_nonneg (pow_nonneg (sq_nonneg _) _) (hypergeomRho_pos hα hβ _).le)
  rw [Real.sqrt_mul_self hK_pos.le, div_self (Complex.ofReal_ne_zero.mpr hK_pos.ne')] at hinner
  have hsq : ‖kHypercat α β k j z‖ ^ 2 = 1 := by
    have hre : (⟪kHypercat α β k j z, kHypercat α β k j z⟫_ℂ).re = (1 : ℂ).re :=
      congrArg Complex.re hinner
    have hself : (⟪kHypercat α β k j z, kHypercat α β k j z⟫_ℂ).re =
        ‖kHypercat α β k j z‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [hself, Complex.one_re] at hre
    exact hre
  nlinarith [norm_nonneg (kHypercat α β k j z)]

/-- Orthonormality of $k$-hypercats: for fixed $z \ne 0$ on the convergence domain, the family
$\{|z; \alpha, \beta; k, j\rangle\}_{j \in \mathrm{Fin}\,k}$ is orthonormal in
`BosonicFockSpace`. -/
theorem orthonormal_kHypercat {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ m, 0 < β m) {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (hz0 : z ≠ 0)
    (hsum : Summable (fun n : ℕ ↦ (‖z‖ ^ 2) ^ n / hypergeomRho α β n)) :
    Orthonormal ℂ (fun j : Fin k ↦ kHypercat α β k j.1 z) := by
  rw [orthonormal_iff_ite]
  intro j l
  have hzj : Summable (fun n : ℕ ↦ (‖z‖ ^ 2) ^ (n * k + j.1) / hypergeomRho α β (n * k + j.1)) :=
    hsum.comp_injective (divMod_inj hk j.1)
  have hzl : Summable (fun n : ℕ ↦ (‖z‖ ^ 2) ^ (n * k + l.1) / hypergeomRho α β (n * k + l.1)) :=
    hsum.comp_injective (divMod_inj hk l.1)
  rw [inner_kHypercat hα hβ hk j.2 l.2 (Or.inl hz0) (Or.inl hz0) hzj hzl]
  by_cases hjl : j = l
  · subst hjl
    have hK_pos : 0 < kHypercatNorm α β k j.1 (‖z‖ ^ 2) :=
      kHypercatNorm_pos hα hβ hk j.1 (sq_nonneg _) (Or.inl (sq_pos_of_pos (norm_pos_iff.mpr hz0)))
        hsum
    simp [Complex.conj_mul', ← Complex.ofReal_pow, Real.sqrt_mul_self hK_pos.le,
      div_self (Complex.ofReal_ne_zero.mpr hK_pos.ne')]
  · have hne : j.1 ≠ l.1 := fun h ↦ hjl (Fin.ext h)
    simp [hjl, hne]

/-- Membership of `kHypercat α β k j z` in the domain of the $k$-th power $\hat{a}_f^k$ of the
hypergeometric annihilation operator. -/
theorem kHypercat_mem_pMapPow_fAnnihilationOp_domain {p q : ℕ}
    {α : Fin p → ℝ} {β : Fin q → ℝ} (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l)
    {k j : ℕ} (hk : 1 ≤ k) (hjk : j < k) {z : ℂ} (hz : z ≠ 0 ∨ j = 0)
    (hsum : Summable (fun n : ℕ ↦ (‖z‖ ^ 2) ^ n / hypergeomRho α β n)) :
    kHypercat α β k j z ∈
      (pMapPow (fAnnihilationOp (fun n ↦ (hypergeomDeformation α β n : ℂ))) k).domain := by
  have hsuper := kHypercat_eq_dft_superposition hα hβ hk hjk hz hsum
  rw [hsuper]
  refine (pMapPow (fAnnihilationOp (fun n ↦ (hypergeomDeformation α β n : ℂ))) k).domain.smul_mem
    _ ?_
  refine (pMapPow (fAnnihilationOp (fun n ↦ (hypergeomDeformation α β n : ℂ))) k).domain.sum_mem
    fun l _ ↦ ?_
  refine (pMapPow (fAnnihilationOp (fun n ↦ (hypergeomDeformation α β n : ℂ))) k).domain.smul_mem
    _ ?_
  refine hypergeomCoherentState_mem_pMapPow_fAnnihilationOp_domain hα hβ ?_ k
  simpa only [norm_rotated_eq] using hsum

private lemma linearPMap_sum {E F : Type*} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F] (T : E →ₗ.[ℂ] F) {ι : Type*} (s : Finset ι)
    (x : ι → T.domain) :
    T (∑ i ∈ s, x i) = ∑ i ∈ s, T (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, T.map_add, ih]

/-- Eigenstate equation for $k$-hypercats under $\hat{a}_f^k$:
$\hat{a}_f^k |z; \alpha, \beta; k, j\rangle = z^k |z; \alpha, \beta; k, j\rangle$. -/
theorem pMapPow_fAnnihilationOp_kHypercat {p q : ℕ}
    {α : Fin p → ℝ} {β : Fin q → ℝ} (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l)
    {k j : ℕ} (hk : 1 ≤ k) (hjk : j < k) {z : ℂ} (hz : z ≠ 0 ∨ j = 0)
    (hsum : Summable (fun n : ℕ ↦ (‖z‖ ^ 2) ^ n / hypergeomRho α β n)) :
    pMapPow (fAnnihilationOp (fun n ↦ (hypergeomDeformation α β n : ℂ))) k
        ⟨kHypercat α β k j z,
          kHypercat_mem_pMapPow_fAnnihilationOp_domain hα hβ hk hjk hz hsum⟩ =
      (z ^ k) • kHypercat α β k j z := by
  set T : BosonicFockSpace →ₗ.[ℂ] BosonicFockSpace :=
    pMapPow (fAnnihilationOp (fun n ↦ (hypergeomDeformation α β n : ℂ))) k
  let ψl : ℕ → BosonicFockSpace := fun l ↦
    hypergeomCoherentState α β (z * Complex.exp (2 * Real.pi * Complex.I * l / k))
  have hmem_l : ∀ l : ℕ, ψl l ∈ T.domain := fun l ↦
    hypergeomCoherentState_mem_pMapPow_fAnnihilationOp_domain hα hβ
      (by simpa only [norm_rotated_eq] using hsum) k
  have heig_l : ∀ l : ℕ, T ⟨ψl l, hmem_l l⟩ = (z ^ k) • ψl l := by
    intro l
    have hsum_l : Summable (fun n : ℕ ↦
        (‖z * Complex.exp (2 * Real.pi * Complex.I * l / k)‖ ^ 2) ^ n / hypergeomRho α β n) := by
      simpa only [norm_rotated_eq] using hsum
    have hpow := pMapPow_fAnnihilationOp_hypergeomCoherentState hα hβ hsum_l k
    have hzk : (z * Complex.exp (2 * Real.pi * Complex.I * l / k)) ^ k = z ^ k := by
      rw [mul_pow, ← Complex.exp_nat_mul]
      have hexp : (k : ℂ) * (2 * Real.pi * Complex.I * l / k) =
          (l : ℂ) * (2 * Real.pi * Complex.I) := by
        have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp
      rw [hexp, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]
    simpa only [hzk] using hpow
  set c : ℂ := (1 / (k : ℂ)) *
    (Real.sqrt (genHypergeomReal α β (‖z‖ ^ 2) / kHypercatNorm α β k j (‖z‖ ^ 2)) : ℂ)
  have hsuper : kHypercat α β k j z = c • ∑ l ∈ Finset.range k,
      Complex.exp (-2 * Real.pi * Complex.I * j * l / k) • ψl l :=
    kHypercat_eq_dft_superposition hα hβ hk hjk hz hsum
  have hmem_sum : (∑ l ∈ Finset.range k,
      Complex.exp (-2 * Real.pi * Complex.I * j * l / k) • ψl l) ∈ T.domain :=
    T.domain.sum_mem fun l _ ↦ T.domain.smul_mem _ (hmem_l l)
  have hsub :
      (⟨kHypercat α β k j z,
          kHypercat_mem_pMapPow_fAnnihilationOp_domain hα hβ hk hjk hz hsum⟩ : T.domain) =
        c • ⟨∑ l ∈ Finset.range k,
          Complex.exp (-2 * Real.pi * Complex.I * j * l / k) • ψl l, hmem_sum⟩ := by
    ext m
    exact congrArg (fun v : BosonicFockSpace ↦ v m) hsuper
  have hsum_sub :
      (⟨∑ l ∈ Finset.range k,
          Complex.exp (-2 * Real.pi * Complex.I * j * l / k) • ψl l, hmem_sum⟩ : T.domain) =
        ∑ l ∈ Finset.range k,
          Complex.exp (-2 * Real.pi * Complex.I * j * l / k) • ⟨ψl l, hmem_l l⟩ := by
    ext m
    simp
  rw [hsub, T.map_smul, hsum_sub, linearPMap_sum]
  have hmap_term : ∀ l ∈ Finset.range k,
      T (Complex.exp (-2 * Real.pi * Complex.I * j * l / k) • ⟨ψl l, hmem_l l⟩) =
        (z ^ k) • (Complex.exp (-2 * Real.pi * Complex.I * j * l / k) • ψl l) := by
    intro l _
    rw [T.map_smul, heig_l l, smul_comm]
  rw [Finset.sum_congr rfl hmap_term, ← Finset.smul_sum, smul_comm, ← hsuper]

private lemma finset_sum_lp_apply {ι : Type*} (s : Finset ι) (v : ι → BosonicFockSpace) (m : ℕ) :
    (∑ i ∈ s, v i) m = ∑ i ∈ s, v i m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih]

/-- For $z = 0$ and any non-vanishing deformation $f$ ($f(m) \ne 0$ for $m \ge 1$), every
element $\psi \in \ker(\hat{a}_f^k)$ is a linear combination of
$\{|0\rangle, \dots, |k - 1\rangle\}$. -/
theorem eq_sum_fockKet_of_pMapPow_fAnnihilationOp_zero {f : ℕ → ℂ}
    (hf : ∀ m, 1 ≤ m → f m ≠ 0) (k : ℕ) {ψ : BosonicFockSpace}
    (hψ : ψ ∈ (pMapPow (fAnnihilationOp f) k).domain)
    (heig : pMapPow (fAnnihilationOp f) k ⟨ψ, hψ⟩ = 0) :
    ψ = ∑ j : Fin k, ψ j.1 • fockKet j.1 := by
  have hvan : ∀ m : ℕ, k ≤ m → ψ m = 0 := fun m hm ↦ by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
    have hcoord := congrArg (fun v : BosonicFockSpace ↦ v n) heig
    rw [pMapPow_fAnnihilationOp_apply_coe f k ψ hψ n, lp.coeFn_zero, Pi.zero_apply,
      mul_eq_zero] at hcoord
    rcases hcoord with hprod | hψ_nk
    · rcases Finset.prod_eq_zero_iff.mp hprod with ⟨r, _, hr⟩
      have hsqrt_ne : (Real.sqrt ((n : ℝ) + (r : ℝ) + 1) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))
      exact absurd hr (mul_ne_zero hsqrt_ne (hf (n + r + 1) (by omega)))
    · exact hψ_nk
  ext m
  rw [finset_sum_lp_apply Finset.univ (fun j : Fin k ↦ ψ j.1 • fockKet j.1) m]
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hmk : m < k
  · rw [Finset.sum_eq_single ⟨m, hmk⟩]
    · simp
    · intro j _ hjm; simp [fockKet_apply, show m ≠ j.1 from fun h ↦ hjm (Fin.ext h.symm)]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [hvan m (Nat.le_of_not_lt hmk)]
    exact (Finset.sum_eq_zero fun j _ ↦ by simp [fockKet_apply, show m ≠ j.1 by omega]).symm

private lemma prod_annihilation_coeff_mul_factorial (f : ℕ → ℂ) (m k : ℕ) :
    (∏ r ∈ Finset.range k, (Real.sqrt (m + r + 1) : ℂ) * f (m + r + 1)) *
        ((Real.sqrt m.factorial : ℂ) * deformedFactorial f m) =
      (Real.sqrt (m + k).factorial : ℂ) * deformedFactorial f (m + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ]
    have hsqrt : (Real.sqrt ((m + k + 1).factorial : ℝ) : ℂ) =
        (Real.sqrt ((m : ℝ) + (k : ℝ) + 1) : ℂ) * (Real.sqrt ((m + k).factorial : ℝ) : ℂ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_one,
        Real.sqrt_mul (by positivity), Complex.ofReal_mul]
    rw [show m + (k + 1) = m + k + 1 by omega, hsqrt, deformedFactorial_succ]
    calc
      ((∏ r ∈ Finset.range k, (Real.sqrt (m + r + 1) : ℂ) * f (m + r + 1)) *
          ((Real.sqrt (m + k + 1) : ℂ) * f (m + k + 1))) *
          ((Real.sqrt m.factorial : ℂ) * deformedFactorial f m) =
        ((Real.sqrt (m + k + 1) : ℂ) * f (m + k + 1)) *
          ((∏ r ∈ Finset.range k, (Real.sqrt (m + r + 1) : ℂ) * f (m + r + 1)) *
            ((Real.sqrt m.factorial : ℂ) * deformedFactorial f m)) := by ring
      _ = ((Real.sqrt (m + k + 1) : ℂ) * f (m + k + 1)) *
          ((Real.sqrt (m + k).factorial : ℂ) * deformedFactorial f (m + k)) := by rw [ih]
      _ = _ := by ring

/-- Eigenspace basis completeness for $k$-hypercats: for any $z \ne 0$ in the convergence domain
of `hypergeomCoherentState α β`, every eigenstate $\psi$ of $\hat{a}_f^k$ with eigenvalue $z^k$
admits the unique orthonormal expansion in the $k$-hypercat basis
$\psi = \sum_{j=0}^{k-1} \langle z; \alpha, \beta; k, j \mid \psi \rangle \,
|z; \alpha, \beta; k, j\rangle$. -/
theorem eq_sum_kHypercat_of_pMapPow_eigenstate {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (hz : z ≠ 0)
    (hsum : Summable (fun n : ℕ ↦ (‖z‖ ^ 2) ^ n / hypergeomRho α β n))
    {ψ : BosonicFockSpace}
    (hψ : ψ ∈
      (pMapPow (fAnnihilationOp (fun n ↦ (hypergeomDeformation α β n : ℂ))) k).domain)
    (heig :
      pMapPow (fAnnihilationOp (fun n ↦ (hypergeomDeformation α β n : ℂ))) k ⟨ψ, hψ⟩ =
        (z ^ k) • ψ) :
    ψ = ∑ j : Fin k, ⟪kHypercat α β k j.1 z, ψ⟫_ℂ • kHypercat α β k j.1 z := by
  let f : ℕ → ℂ := fun n ↦ (hypergeomDeformation α β n : ℂ)
  have hstep : ∀ m : ℕ,
      (Real.sqrt (hypergeomRho α β (m + k)) : ℂ) * ψ (m + k) =
        z ^ k * ((Real.sqrt (hypergeomRho α β m) : ℂ) * ψ m) := fun m ↦ by
    have hcoord := congrArg (fun v : BosonicFockSpace ↦ v m) heig
    rw [pMapPow_fAnnihilationOp_apply_coe f k ψ hψ m, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul] at hcoord
    rw [sqrt_hypergeomRho_eq_mul_deformedFactorial' hα hβ (m + k),
      sqrt_hypergeomRho_eq_mul_deformedFactorial' hα hβ m,
      ← prod_annihilation_coeff_mul_factorial f m k]
    calc
      (∏ r ∈ Finset.range k, (Real.sqrt (m + r + 1) : ℂ) * f (m + r + 1)) *
          ((Real.sqrt m.factorial : ℂ) * deformedFactorial f m) * ψ (m + k) =
        ((∏ r ∈ Finset.range k, (Real.sqrt (m + r + 1) : ℂ) * f (m + r + 1)) * ψ (m + k)) *
          ((Real.sqrt m.factorial : ℂ) * deformedFactorial f m) := by ring
      _ = (z ^ k * ψ m) * ((Real.sqrt m.factorial : ℂ) * deformedFactorial f m) := by rw [hcoord]
      _ = _ := by ring
  have hrec : ∀ (j n : ℕ),
      (Real.sqrt (hypergeomRho α β (n * k + j)) : ℂ) * ψ (n * k + j) =
        (z ^ k) ^ n * ((Real.sqrt (hypergeomRho α β j) : ℂ) * ψ j) := fun j n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show (n + 1) * k + j = (n * k + j) + k by ring, hstep, ih, pow_succ']; ring
  let c : Fin k → ℂ := fun j ↦
    ((Real.sqrt (kHypercatNorm α β k j.1 (‖z‖ ^ 2)) : ℂ) *
      (Real.sqrt (hypergeomRho α β j.1) : ℂ) / z ^ j.1) * ψ j.1
  have hψ_eq : ψ = ∑ j : Fin k, c j • kHypercat α β k j.1 z := by
    ext m
    rw [finset_sum_lp_apply Finset.univ (fun j : Fin k ↦ c j • kHypercat α β k j.1 z) m]
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    let j0 : Fin k := ⟨m % k, Nat.mod_lt m hk⟩
    have hm_decomp : (m / k) * k + j0.1 = m := by
      change (m / k) * k + m % k = m; rw [mul_comm, Nat.div_add_mod]
    have hsub_sum : Summable (fun n : ℕ ↦
        (‖z‖ ^ 2) ^ (n * k + j0.1) / hypergeomRho α β (n * k + j0.1)) :=
      hsum.comp_injective (divMod_inj hk j0.1)
    have hK_pos : 0 < kHypercatNorm α β k j0.1 (‖z‖ ^ 2) :=
      kHypercatNorm_pos hα hβ hk j0.1 (sq_nonneg _)
        (Or.inl (sq_pos_of_pos (norm_pos_iff.mpr hz))) hsum
    have hK_ne : (Real.sqrt (kHypercatNorm α β k j0.1 (‖z‖ ^ 2)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hK_pos)
    have hrho_ne : (Real.sqrt (hypergeomRho α β m) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (hypergeomRho_pos hα hβ m))
    have hzj_ne : z ^ j0.1 ≠ 0 := pow_ne_zero _ hz
    symm
    rw [Finset.sum_eq_single j0]
    · rw [kHypercat_apply hα hβ hk j0.2 (Or.inl hz) hsub_sum m, ite_eq_left (rfl : m % k = j0.1)]
      dsimp only [c]
      have hrec_m := hrec j0.1 (m / k)
      rw [hm_decomp] at hrec_m
      have hz_pow : z ^ m = (z ^ k) ^ (m / k) * z ^ j0.1 := by
        conv_lhs => rw [← hm_decomp, pow_add, mul_comm (m / k) k, pow_mul]
      rw [hz_pow]
      have hmul :
          ((Real.sqrt (kHypercatNorm α β k j0.1 (‖z‖ ^ 2)) : ℂ) *
              (Real.sqrt (hypergeomRho α β j0.1) : ℂ) / z ^ j0.1 * ψ j0.1) *
            (((Real.sqrt (kHypercatNorm α β k j0.1 (‖z‖ ^ 2)) : ℂ))⁻¹ *
              ((z ^ k) ^ (m / k) * z ^ j0.1 / (Real.sqrt (hypergeomRho α β m) : ℂ))) =
            ((z ^ k) ^ (m / k) * ((Real.sqrt (hypergeomRho α β j0.1) : ℂ) * ψ j0.1)) /
              (Real.sqrt (hypergeomRho α β m) : ℂ) := by
        field_simp
      rw [hmul, ← hrec_m]
      field_simp
    · intro j _ hjj0
      have hsub_j : Summable (fun n : ℕ ↦
          (‖z‖ ^ 2) ^ (n * k + j.1) / hypergeomRho α β (n * k + j.1)) :=
        hsum.comp_injective (divMod_inj hk j.1)
      have hne_mod : m % k ≠ j.1 := fun h ↦ hjj0 (Fin.ext h.symm)
      rw [kHypercat_apply hα hβ hk j.2 (Or.inl hz) hsub_j m, ite_eq_right hne_mod, mul_zero]
    · intro hm; exact absurd (Finset.mem_univ j0) hm
  have hc_inner : ∀ l : Fin k, ⟪kHypercat α β k l.1 z, ψ⟫_ℂ = c l := fun l ↦ by
    rw [hψ_eq, inner_sum, Finset.sum_eq_single l]
    · rw [inner_smul_right, (orthonormal_iff_ite.mp (orthonormal_kHypercat hα hβ hk hz hsum)) l l]
      simp
    · intro j _ hjl
      rw [inner_smul_right, (orthonormal_iff_ite.mp (orthonormal_kHypercat hα hβ hk hz hsum)) l j]
      simp [hjl.symm]
    · intro hl; exact absurd (Finset.mem_univ l) hl
  exact hψ_eq.trans (Finset.sum_congr rfl fun j _ ↦ by rw [hc_inner j])

end Papers.arxiv_1910_08180
end

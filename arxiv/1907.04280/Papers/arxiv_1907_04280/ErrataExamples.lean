module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Mañas, "Revisiting Biorthogonal
   Polynomials. An $LU$ factorization discussion", arXiv:1907.04280,
   https://arxiv.org/abs/1907.04280. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1907_04280.ChristoffelGeneral
public import Papers.arxiv_1907_04280.ClassicalOperators
public import Papers.arxiv_1907_04280.QuasiDetAndSpectral
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.Algebra.Polynomial

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Explicit Counterexamples for Compiled Formula Discrepancies

Standard-Lean-axioms witnesses on canonical carriers for compiled formula discrepancies in
Manuel Mañas's *"Revisiting Biorthogonal Polynomials. An $LU$ factorization discussion"*
(`arXiv:1907.04280`, `paper.tex`). See `README.md` (`## Formalization Notes`) for line-by-line
documentation and repairs.

## Main declarations

* `Papers.arxiv_1907_04280.erratum_389_gram_expansion_zero_index`: `paper.tex:389–390`
  (Section 2.3) starts the Gram expansion sums at $k = 1, l = 1$ instead of $0$.
* `Papers.arxiv_1907_04280.erratum_459_divergent_of_abs_lt`,
  `Papers.arxiv_1907_04280.erratum_459_sign_flip`: `paper.tex:459` (Section 2.3) writes
  $(\chi(x))^\top \chi^*(y) = (x - y)^{-1}$ for $|y| < |x|$ (true identity is $(y - x)^{-1}$ for
  $|x| < |y|$).
* `Papers.arxiv_1907_04280.erratum_615_quasidet_bottom_row`: `paper.tex:615` (Section 3.1)
  prints $(A_{1,3}, A_{2,3}, \boxed{A_{3,3}})$ in the bottom row of $\Theta_{\{1,2\}}(A)$ instead
  of $(A_{3,1}, A_{3,2}, \boxed{A_{3,3}})$.
* `Papers.arxiv_1907_04280.erratum_636_block_inv_missing_inv`: `paper.tex:636` (Section 3.1)
  omits the Schur-complement inverse exponent in the $(1,2)$ block of the block matrix inverse.
* `Papers.arxiv_1907_04280.erratum_666_borderedPoly2_index_swap`: `paper.tex:666` (Section 3.1,
  Proposition 7) prints $G_{k, k-1}$ instead of $G_{k-1, k}$ in the bordered matrix for
  $P_{2,k}(x)$.
* `Papers.arxiv_1907_04280.erratum_739_secondKindSeries₂`,
  `Papers.arxiv_1907_04280.erratum_739_secondKindComplex₂`: `paper.tex:739` (Section 3.2,
  Proposition 8) writes $C_2(z) = H S_1^{-1} \chi^*(z)$ instead of $H S_1^{-\top} \chi^*(z)$.
* `Papers.arxiv_1907_04280.erratum_880_cdKernel_proj_upper_limit`: `paper.tex:880–883`
  (Section 3.4, Proposition 12) writes upper summation limit $n$ instead of $\min(n, m)$ for
  arbitrary $m \in \mathbb{N}$ (and $C_j$ for $\lambda_j$).
* `Papers.arxiv_1907_04280.erratum_1325_hermite_eigenvalue`,
  `Papers.arxiv_1907_04280.erratum_1333_laguerre_eigenvalue`,
  `Papers.arxiv_1907_04280.erratum_1342_jacobi_eigenvalue`: `paper.tex:1325, 1333, 1342`
  (Section 5) misprint the eigenvalues $N_n$ for Hermite ($-n$ vs $-2n$), Laguerre ($-2n$ vs $-n$),
  and Jacobi ($-n(\beta - \alpha + 1 + n)$ vs $-n(\alpha + \beta + 1 + n)$).
* `Papers.arxiv_1907_04280.erratum_1338_jacobi_gamma_zero_sum`: `paper.tex:1338, 1341`
  (Section 5) divide by $(\alpha + \beta + 1)\Gamma(\alpha + \beta + 1)$ for $n = 0$, hitting a
  simple Gamma pole at Chebyshev parameters $\alpha = \beta = -1/2$ where $H_0 = \pi$.
* `Papers.arxiv_1907_04280.erratum_1409_christoffel_spurious_W_G`: `paper.tex:1409`
  (Section 6.2, Proposition 30) inserts a spurious $W_G(y)$ factor into the pure Christoffel
  bilinear form identity.
* `Papers.arxiv_1907_04280.erratum_1475_linearSpectral_dirac_factor`: `paper.tex:1475`
  (Section 6.2, Proposition 34) multiplies the Dirac mass sum by $W_G(x)$ instead of $W_C(x)$,
  annihilating every $l = 0$ Dirac mass.
* `Papers.arxiv_1907_04280.erratum_1644_generalChristoffel_kernel_index`: `paper.tex:1644`
  (Section 6.3, Proposition 38) writes kernel index $n - 1$ instead of $n$ in $\hat{P}_{2,n}(y)$.
* `Papers.arxiv_1907_04280.erratum_1772_geronimus_normSq_quasiDet`: `paper.tex:1772`
  (Section 6.4, Proposition 42) prints $H_n$ instead of $H_{n-1}$ in the top-right entry of the
  bordered quasi-determinant for $\check{H}_n$.

## Source correspondence

* `paper.tex` (`arXiv:1907.04280`): compiled formula displays at lines 389–390, 459, 615, 636,
  666, 739, 880–883, 1325, 1333, 1338, 1341, 1342, 1409, 1475, 1644, and 1772.

## Formalization notes

See `README.md` (`## Formalization Notes`) for full discrepancy notes and repairs.
-/

public section

noncomputable section

open Finset Filter MeasureTheory Polynomial
open scoped Matrix

namespace Papers.arxiv_1907_04280

private lemma poly₁_zero {B : ℝ[X] →ₗ[ℝ] ℝ[X] →ₗ[ℝ] ℝ} (d : GaussBorelData B) :
    poly₁ d 0 = 1 := by
  rw [poly₁_def, range_one, sum_singleton, pow_zero, mul_one, d.hS₁.2 0, C_1]

private lemma poly₂_zero {B : ℝ[X] →ₗ[ℝ] ℝ[X] →ₗ[ℝ] ℝ} (d : GaussBorelData B) :
    poly₂ d 0 = 1 := by
  rw [poly₂_def, range_one, sum_singleton, pow_zero, mul_one, d.hS₂.2 0, C_1]

private lemma poly₁_one {B : ℝ[X] →ₗ[ℝ] ℝ[X] →ₗ[ℝ] ℝ} (d : GaussBorelData B) :
    poly₁ d 1 = X + C (d.S₁ 1 0) := by
  rw [poly₁_def, sum_range_succ, sum_range_one, pow_zero, pow_one, mul_one, d.hS₁.2 1,
    C_1, one_mul, add_comm]

private lemma poly₂_one {B : ℝ[X] →ₗ[ℝ] ℝ[X] →ₗ[ℝ] ℝ} (d : GaussBorelData B) :
    poly₂ d 1 = X + C (d.S₂ 1 0) := by
  rw [poly₂_def, sum_range_succ, sum_range_one, pow_zero, pow_one, mul_one, d.hS₂.2 1,
    C_1, one_mul, add_comm]

private lemma bilinear_C_left (B : ℝ[X] →ₗ[ℝ] ℝ[X] →ₗ[ℝ] ℝ) (c : ℝ) (q : ℝ[X]) :
    B (C c) q = c * B 1 q := by
  rw [← mul_one (C c), ← smul_eq_C_mul, map_smul, LinearMap.smul_apply, smul_eq_mul]

private lemma bilinear_C_right (B : ℝ[X] →ₗ[ℝ] ℝ[X] →ₗ[ℝ] ℝ) (p : ℝ[X]) (c : ℝ) :
    B p (C c) = c * B p 1 := by
  rw [← mul_one (C c), ← smul_eq_C_mul, map_smul, smul_eq_mul]

/-! ### 1. Cauchy Kernel Geometric Series (`paper.tex:459`, Section 2.3) -/

/-- `paper.tex:459` asserts `(\chi(x))^\top \chi^*(y) = (x - y)⁻¹` for `|y| < |x|`: at
`x = 2, y = 1` (`|y| < |x|`), the geometric series `∑ n, 2^n` diverges. -/
theorem erratum_459_divergent_of_abs_lt :
    (|(1 : ℝ)| < |(2 : ℝ)|) ∧
      ¬ Summable (fun n : ℕ ↦ monomialVec (2 : ℝ) n * invMonomialVec (1 : ℝ) n) := by
  have hterm : (fun n : ℕ ↦ monomialVec (2 : ℝ) n * invMonomialVec (1 : ℝ) n) =
      fun n : ℕ ↦ (2 : ℝ) ^ n := by
    ext n; simp [monomialVec_apply, invMonomialVec_apply]
  refine ⟨by norm_num, ?_⟩
  rw [hterm]
  exact fun hs ↦ by
    have h1 : ¬ (‖(2 : ℝ)‖ < 1) := by norm_num
    exact h1 (summable_geometric_iff_norm_lt_one.mp hs)

/-- Even on the convergent region `|x| < |y|` (`x = 1, y = 2`), the series sums to `(y - x)⁻¹`,
disproving `(x - y)⁻¹`. -/
theorem erratum_459_sign_flip :
    (|(1 : ℝ)| < |(2 : ℝ)|) ∧
      (∑' n : ℕ, monomialVec (1 : ℝ) n * invMonomialVec (2 : ℝ) n) = (2 - 1 : ℝ)⁻¹ ∧
      (∑' n : ℕ, monomialVec (1 : ℝ) n * invMonomialVec (2 : ℝ) n) ≠ (1 - 2 : ℝ)⁻¹ := by
  have hterm : (fun n : ℕ ↦ monomialVec (1 : ℝ) n * invMonomialVec (2 : ℝ) n) =
      fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
    ext n; rw [monomialVec_apply, invMonomialVec_apply, pow_succ']; simp
  have hsum : (∑' n : ℕ, monomialVec (1 : ℝ) n * invMonomialVec (2 : ℝ) n) = (2 - 1 : ℝ)⁻¹ := by
    rw [hterm, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  refine ⟨by norm_num, hsum, ?_⟩
  rw [hsum]; norm_num

/-! ### 2. Block Matrix Inverse (`paper.tex:636`, Section 3.1) -/

/-- `paper.tex:636` omits the inverse exponent on `(A₂₂ - A₂₁ A₁₁⁻¹ A₁₂)` in the `(1, 2)`
block of the block matrix inverse. -/
theorem erratum_636_block_inv_missing_inv :
    let A₁₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let A₁₂ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let A₂₁ : Matrix (Fin 1) (Fin 1) ℝ := 0
    let A₂₂ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal (fun _ : Fin 1 ↦ (2 : ℝ))
    let M := Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂
    IsUnit M ∧
      M⁻¹ (Sum.inl 0) (Sum.inr 0) = -(1 / 2 : ℝ) ∧
      (-A₁₁⁻¹ * A₁₂ * (A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂)) 0 0 ≠ M⁻¹ (Sum.inl 0) (Sum.inr 0) := by
  intro A₁₁ A₁₂ A₂₁ A₂₂ M
  let Minv : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
    Matrix.fromBlocks 1 (Matrix.diagonal (fun _ ↦ -(1 / 2 : ℝ))) 0
      (Matrix.diagonal (fun _ ↦ (1 / 2 : ℝ)))
  have hmul : M * Minv = 1 := by
    rw [Matrix.fromBlocks_multiply]
    ext a b
    rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;>
      simp [A₁₁, A₁₂, A₂₁, A₂₂]
  have hmul2 : Minv * M = 1 := by
    rw [Matrix.fromBlocks_multiply]
    ext a b
    rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;>
      simp [A₁₁, A₁₂, A₂₁, A₂₂]
  have hunit : IsUnit M := ⟨⟨M, Minv, hmul, hmul2⟩, rfl⟩
  have hinv : M⁻¹ = Minv := Matrix.inv_eq_right_inv hmul
  refine ⟨hunit, ?_, ?_⟩
  · rw [hinv]; simp [Minv]
  · rw [hinv]
    simp [A₁₁, A₁₂, A₂₁, A₂₂, Minv, Matrix.mul_apply]
    norm_num

/-! ### 3. Second-Kind Function `C₂(z)` (`paper.tex:739`) -/

private lemma integral_Ioo_one_sub_mul_X :
    ∫ x in Set.Ioo (-1 : ℝ) 1, (x : ℝ) * (1 - x) = -(2 / 3 : ℝ) := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have h : (fun x : ℝ ↦ x * (1 - x)) = fun x ↦ x - x ^ 2 := by ext x; ring
  rw [h, intervalIntegral.integral_sub ((by fun_prop : Continuous fun x : ℝ ↦ x).intervalIntegrable
    (-1) 1) ((by fun_prop : Continuous fun x : ℝ ↦ x ^ 2).intervalIntegrable (-1) 1),
    integral_id, integral_pow]
  norm_num

/-- `paper.tex:739` writes `C₂(z) = H S₁⁻¹ χ*(z)` instead of `H S₁⁻ᵀ χ*(z)`: for the genuine
quasi-definite Jacobi weight `u_{1,0}(x) = 1 - x` on `(-1, 1)`, the `z⁻²` coefficient of
`C_{2,0}(z)` is `-2 / 3 ≠ 0 = (H S₁⁻¹)_{0, 1}`, and the complex Cauchy integral at `z = 10`
differs from `∑' l, (H S₁⁻¹)_{0, l} * 10^{-(l+1)} = 1 / 5`. -/
theorem erratum_739_secondKindSeries₂ :
    let w := jacobiPearsonWeight 1 0 (by norm_num) (by norm_num)
    let d := canonicalGaussBorel w.bilinearForm (jacobiPearsonWeight_isQuasiDefinite 1 0 _ _)
    secondKindSeries₂ d 0 1 = -(2 / 3 : ℝ) ∧
      Matrix.infMul (Matrix.infDiag d.H) (Matrix.infLowerInv d.S₁) 0 1 = 0 ∧
      secondKindSeries₂ d 0 1 ≠
        Matrix.infMul (Matrix.infDiag d.H) (Matrix.infLowerInv d.S₁) 0 1 := by
  intro w d
  have h01 : secondKindSeries₂ d 0 1 = -(2 / 3 : ℝ) := by
    rw [secondKindSeries₂_apply, poly₂_zero, pow_one, PearsonWeightData.bilinearForm_eq_setIntegral,
      jacobiPearsonWeight_lo, jacobiPearsonWeight_hi, pearsonDomain_coe_coe]
    have heq : ∫ x in Set.Ioo (-1 : ℝ) 1,
          (X : ℝ[X]).eval x * (1 : ℝ[X]).eval x * w.u x =
        ∫ x in Set.Ioo (-1 : ℝ) 1, x * (1 - x) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      dsimp only [w]
      rw [jacobiPearsonWeight_u, ite_eq_left_iff.mpr fun h ↦ absurd hx h]
      simp
    rw [heq]; exact integral_Ioo_one_sub_mul_X
  have hrhs : Matrix.infMul (Matrix.infDiag d.H) (Matrix.infLowerInv d.S₁) 0 1 = 0 := by
    rw [Matrix.infDiag_infMul, Matrix.infLowerInv_of_lt d.S₁ (by norm_num : 0 < 1), mul_zero]
  refine ⟨h01, hrhs, ?_⟩
  rw [h01, hrhs]; norm_num

/-- Complex analytic counterexample for `paper.tex:739` at `z = 10` on the finite Jacobi measure
`(1 - x) dx` on `(-1, 1)`. -/
theorem erratum_739_secondKindComplex₂ :
    let w := jacobiPearsonWeight 1 0 (by norm_num) (by norm_num)
    let d := canonicalGaussBorel w.bilinearForm (jacobiPearsonWeight_isQuasiDefinite 1 0 _ _)
    let μ : Measure ℝ := (volume.restrict (Set.Ioo (-1 : ℝ) 1)).withDensity
      fun x ↦ ENNReal.ofReal (1 - x)
    IsFiniteMeasure μ ∧
      μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0 ∧
      secondKindComplex₂ (fun k ↦ (poly₂ d k).map Complex.ofRealHom) μ 0 (10 : ℂ) ≠
        ∑' l : ℕ, ((Matrix.infMul (Matrix.infDiag d.H) (Matrix.infLowerInv d.S₁) 0 l : ℝ) : ℂ) *
          invMonomialVec (10 : ℂ) l := by
  intro w d μ
  have hint_w : IntegrableOn (fun x : ℝ ↦ 1 - x) (Set.Ioo (-1 : ℝ) 1) volume := by
    refine (w.hintegrable 1 1).integrableOn.congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
    dsimp only [w]
    rw [jacobiPearsonWeight_u, ite_eq_left_iff.mpr fun h ↦ absurd hx h]
    simp
  have hfin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    refine lt_of_le_of_lt
      (setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ fun x hx ↦ ?_))
      hint_w.hasFiniteIntegral
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by linarith [hx.2])]
  have hsupp : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0 := by
    rw [withDensity_apply _ measurableSet_Icc.compl,
      setLIntegral_eq_zero_iff measurableSet_Icc.compl
        (by fun_prop : Measurable fun x : ℝ ↦ ENNReal.ofReal (1 - x))]
    exact ae_restrict_of_forall_mem measurableSet_Ioo fun x hx hnot ↦
      absurd (Set.Ioo_subset_Icc_self hx) hnot
  have hH0 : d.H 0 = 2 := by
    have hfac0 : w.bilinearForm 1 1 = d.H 0 := by
      have h1 := orthogonality_poly₁_monomial d (k := 0) (l := 0) le_rfl
      rw [poly₁_zero, pow_zero] at h1
      simpa only [↓reduceIte] using h1
    have hjb := jacobiPearsonWeight_H_zero 1 0 (by norm_num) (by norm_num) (by norm_num)
    dsimp only [w] at hfac0
    rw [hfac0] at hjb
    rw [hjb]
    norm_num [Real.Gamma_two, Real.Gamma_one]
  have hsum : (∑' l : ℕ, ((Matrix.infMul (Matrix.infDiag d.H)
      (Matrix.infLowerInv d.S₁) 0 l : ℝ) : ℂ) * invMonomialVec (10 : ℂ) l) = (1 / 5 : ℂ) := by
    have hzero : ∀ l : ℕ, l ≠ 0 →
        ((Matrix.infMul (Matrix.infDiag d.H) (Matrix.infLowerInv d.S₁) 0 l : ℝ) : ℂ) *
          invMonomialVec (10 : ℂ) l = 0 := by
      intro l hl
      rw [Matrix.infDiag_infMul, Matrix.infLowerInv_of_lt d.S₁ (Nat.pos_of_ne_zero hl),
        mul_zero, Complex.ofReal_zero, zero_mul]
    rw [tsum_eq_single 0 hzero, Matrix.infDiag_infMul, Matrix.infLowerInv_diag, d.hS₁.2 0,
      inv_one, mul_one, hH0, invMonomialVec_apply]
    norm_num
  have hC2 : secondKindComplex₂ (fun k ↦ (poly₂ d k).map Complex.ofRealHom) μ 0 (10 : ℂ) =
      ((∫ x in Set.Ioo (-1 : ℝ) 1, (10 - x)⁻¹ * (1 - x) : ℝ) : ℂ) := by
    rw [secondKindComplex₂_def, poly₂_zero, Polynomial.map_one]
    simp only [eval_one, mul_one, μ, integral_withDensity_eq_integral_toReal_smul
      (by fun_prop : Measurable fun x : ℝ ↦ ENNReal.ofReal (1 - x))
      (ae_restrict_of_forall_mem measurableSet_Ioo fun _ _ ↦ ENNReal.ofReal_lt_top)]
    have hcast : (fun x : ℝ ↦
        (ENNReal.ofReal (1 - x)).toReal • ((10 : ℂ) - (x : ℂ))⁻¹) =ᵐ[volume.restrict
        (Set.Ioo (-1 : ℝ) 1)]
        fun x : ℝ ↦ (((10 - x)⁻¹ * (1 - x) : ℝ) : ℂ) := by
      refine ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ ?_
      dsimp only
      rw [ENNReal.toReal_ofReal (by linarith [hx.2]), Complex.real_smul, Complex.ofReal_mul,
        Complex.ofReal_inv, Complex.ofReal_sub]
      norm_num; ring
    rw [integral_congr_ae hcast]
    exact integral_complex_ofReal
  have hint_real : ∫ x in Set.Ioo (-1 : ℝ) 1, (10 - x)⁻¹ * (1 - x) < (1 / 5 : ℝ) := by
    have hmain : ∫ x in Set.Ioo (-1 : ℝ) 1, (10 - x)⁻¹ * (1 - x) =
        (∫ x in Set.Ioo (-1 : ℝ) 1, (1 - x) / 10) +
          ∫ x in Set.Ioo (-1 : ℝ) 1, x * (1 - x) / (10 * (10 - x)) := by
      have hi1 : IntegrableOn (fun x : ℝ ↦ (1 - x) / 10) (Set.Ioo (-1 : ℝ) 1) volume :=
        ContinuousOn.integrableOn_Icc (by fun_prop) |>.mono_set Set.Ioo_subset_Icc_self
      have hi2 : IntegrableOn (fun x : ℝ ↦ x * (1 - x) / (10 * (10 - x)))
          (Set.Ioo (-1 : ℝ) 1) volume := by
        refine ContinuousOn.integrableOn_Icc (fun x hx ↦ ?_) |>.mono_set Set.Ioo_subset_Icc_self
        exact ContinuousAt.continuousWithinAt (by
          refine ((continuousAt_id.mul (continuousAt_const.sub continuousAt_id)).div
            (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)) ?_)
          have : x ≤ 1 := hx.2
          linarith)
      rw [← integral_add hi1 hi2]
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      have h10 : 10 - x ≠ 0 := by linarith [hx.2]
      field_simp; ring
    have hfirst : ∫ x in Set.Ioo (-1 : ℝ) 1, (1 - x) / 10 = (1 / 5 : ℝ) := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        intervalIntegral.integral_div, intervalIntegral.integral_sub
          ((by fun_prop : Continuous fun _ : ℝ ↦ (1 : ℝ)).intervalIntegrable (-1) 1)
          ((by fun_prop : Continuous fun x : ℝ ↦ x).intervalIntegrable (-1) 1),
        intervalIntegral.integral_const, integral_id]
      norm_num
    have hsecond_neg : ∫ x in Set.Ioo (-1 : ℝ) 1, x * (1 - x) / (10 * (10 - x)) < 0 := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      have hc : ContinuousOn (fun x : ℝ ↦ x * (1 - x) / (10 * (10 - x))) (Set.Icc (-1) 1) := by
        intro x hx
        exact ContinuousAt.continuousWithinAt (by
          refine ((continuousAt_id.mul (continuousAt_const.sub continuousAt_id)).div
            (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)) ?_)
          have : x ≤ 1 := hx.2
          linarith)
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        ((hc.mono (Set.Icc_subset_Icc le_rfl (by norm_num))).intervalIntegrable_of_Icc (μ := volume)
          (by norm_num : (-1 : ℝ) ≤ 0))
        ((hc.mono (Set.Icc_subset_Icc (by norm_num) le_rfl)).intervalIntegrable_of_Icc (μ := volume)
          (by norm_num : (0 : ℝ) ≤ 1))
      rw [← hsplit]
      have hL : ∫ x in (-1 : ℝ)..0, x * (1 - x) / (10 * (10 - x)) ≤
          ∫ x in (-1 : ℝ)..0, x * (1 - x) / 110 := by
        refine intervalIntegral.integral_mono_on (by norm_num)
          ((hc.mono (Set.Icc_subset_Icc le_rfl (by norm_num))).intervalIntegrable_of_Icc
            (by norm_num : (-1 : ℝ) ≤ 0))
          (((continuous_id.mul (continuous_const.sub continuous_id)).div_const _).intervalIntegrable
            (-1) 0)
          fun x hx ↦ ?_
        have hx0 : x ≤ 0 := hx.2
        have hx1 : -1 ≤ x := hx.1
        have hnum : x * (1 - x) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hx0 (by linarith)
        have hden : (10 * (10 - x)) ≤ 110 := by linarith
        have hdenpos : 0 < 10 * (10 - x) := by linarith
        rw [div_le_div_iff₀ hdenpos (by norm_num)]
        nlinarith
      have hR : ∫ x in (0 : ℝ)..1, x * (1 - x) / (10 * (10 - x)) ≤
          ∫ x in (0 : ℝ)..1, x * (1 - x) / 90 := by
        refine intervalIntegral.integral_mono_on (by norm_num)
          ((hc.mono (Set.Icc_subset_Icc (by norm_num) le_rfl)).intervalIntegrable_of_Icc
            (by norm_num : (0 : ℝ) ≤ 1))
          (((continuous_id.mul (continuous_const.sub continuous_id)).div_const _).intervalIntegrable
            0 1)
          fun x hx ↦ ?_
        have hx0 : 0 ≤ x := hx.1
        have hx1 : x ≤ 1 := hx.2
        have hnum : 0 ≤ x * (1 - x) := mul_nonneg hx0 (by linarith)
        have hden : 90 ≤ 10 * (10 - x) := by linarith
        have hdenpos : 0 < 10 * (10 - x) := by linarith
        rw [div_le_div_iff₀ hdenpos (by norm_num)]
        nlinarith
      have hLval : ∫ x in (-1 : ℝ)..0, x * (1 - x) / 110 = -(1 / 132 : ℝ) := by
        have hfn : (fun x : ℝ ↦ x * (1 - x) / 110) = fun x ↦ (x - x ^ 2) / 110 := by ext x; ring
        rw [hfn, intervalIntegral.integral_div, intervalIntegral.integral_sub
            ((by fun_prop : Continuous fun x : ℝ ↦ x).intervalIntegrable (-1) 0)
            ((by fun_prop : Continuous fun x : ℝ ↦ x ^ 2).intervalIntegrable (-1) 0),
          integral_id, integral_pow]
        norm_num
      have hRval : ∫ x in (0 : ℝ)..1, x * (1 - x) / 90 = (1 / 540 : ℝ) := by
        have hfn : (fun x : ℝ ↦ x * (1 - x) / 90) = fun x ↦ (x - x ^ 2) / 90 := by ext x; ring
        rw [hfn, intervalIntegral.integral_div, intervalIntegral.integral_sub
            ((by fun_prop : Continuous fun x : ℝ ↦ x).intervalIntegrable 0 1)
            ((by fun_prop : Continuous fun x : ℝ ↦ x ^ 2).intervalIntegrable 0 1),
          integral_id, integral_pow]
        norm_num
      linarith
    linarith
  refine ⟨hfin, hsupp, ?_⟩
  rw [hC2, hsum]
  intro heq
  have hre := congrArg Complex.re heq
  simp only [Complex.ofReal_re] at hre
  norm_num at hre
  linarith

/-! ### 4. Classical Differential Operator Eigenvalues (`paper.tex:1325, 1333, 1342`) -/

/-- `paper.tex:1325` prints `N_n = -n` for Hermite polynomials; for `n = 1`, the eigenvalue is
`-2 ≠ -1`. -/
theorem erratum_1325_hermite_eigenvalue
    (d : GaussBorelData hermitePearsonWeight.bilinearForm) :
    classicalDiffOpInfMatrix hermitePearsonWeight 1 1 = -2 ∧
      classicalDiffOp hermitePearsonWeight (poly₁ d 1) ≠ (-1 : ℝ) • poly₁ d 1 := by
  refine ⟨by rw [classicalDiffOpInfMatrix_diag]; simp, fun h ↦ ?_⟩
  have hc := congrArg (fun p : ℝ[X] ↦ p.coeff 1) h
  rw [poly₁_one, classicalDiffOp_apply, hermitePearsonWeight_p₂, hermitePearsonWeight_p₁] at hc
  simp only [derivative_add, derivative_X, derivative_C, derivative_one, add_zero, zero_add,
    mul_zero, mul_one] at hc
  rw [show (2 : ℝ[X]) = C (2 : ℝ) from (map_ofNat C 2).symm] at hc
  simp only [coeff_neg, smul_eq_C_mul, coeff_C_mul, coeff_add, coeff_X, coeff_C] at hc
  norm_num at hc

/-- `paper.tex:1333` prints `(N_α)_n = -2n` for Laguerre polynomials; for `α = 0, n = 1`, the
eigenvalue is `-1 ≠ -2`. -/
theorem erratum_1333_laguerre_eigenvalue :
    let w := laguerrePearsonWeight 0 (by norm_num)
    let d := canonicalGaussBorel w.bilinearForm (laguerrePearsonWeight_isQuasiDefinite 0 _)
    classicalDiffOpInfMatrix w 1 1 = -1 ∧
      classicalDiffOp w (poly₁ d 1) ≠ (-2 : ℝ) • poly₁ d 1 := by
  intro w d
  refine ⟨by dsimp only [w]; rw [classicalDiffOpInfMatrix_diag]; simp, fun h ↦ ?_⟩
  have hc := congrArg (fun p : ℝ[X] ↦ p.coeff 1) h
  dsimp only [w] at hc
  rw [poly₁_one, classicalDiffOp_apply, laguerrePearsonWeight_p₂, laguerrePearsonWeight_p₁] at hc
  simp only [derivative_add, derivative_X, derivative_C, add_zero, mul_one, C_0, zero_sub] at hc
  simp only [coeff_add, coeff_one, coeff_neg, coeff_X, smul_eq_C_mul, coeff_C_mul, coeff_C] at hc
  norm_num at hc

/-- `paper.tex:1342` prints `(N_{α,β})_n = -n(β - α + 1 + n)` for Jacobi polynomials; for
`α = 1, β = 0, n = 1`, the actual eigenvalue is `-3` whereas the printed formula gives `-1`. -/
theorem erratum_1342_jacobi_eigenvalue :
    let w := jacobiPearsonWeight 1 0 (by norm_num) (by norm_num)
    let d := canonicalGaussBorel w.bilinearForm (jacobiPearsonWeight_isQuasiDefinite 1 0 _ _)
    classicalDiffOpInfMatrix w 1 1 = -3 ∧
      classicalDiffOp w (poly₁ d 1) ≠ (-1 * (0 - 1 + 1 + 1) : ℝ) • poly₁ d 1 := by
  intro w d
  refine ⟨by dsimp only [w]; rw [classicalDiffOpInfMatrix_diag]; simp; ring, fun h ↦ ?_⟩
  have hc := congrArg (fun p : ℝ[X] ↦ p.coeff 1) h
  dsimp only [w] at hc
  rw [poly₁_one, classicalDiffOp_apply, jacobiPearsonWeight_p₂, jacobiPearsonWeight_p₁] at hc
  simp only [derivative_add, derivative_sub, derivative_one, derivative_X, derivative_X_pow,
    derivative_C, add_zero, zero_sub, mul_zero, mul_one, one_mul, sub_zero, C_1] at hc
  simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat, coeff_add, coeff_sub, coeff_neg,
    coeff_X, coeff_one, smul_eq_C_mul, coeff_C_mul, coeff_C] at hc
  norm_num at hc

/-! ### 5. Hankel Linear Spectral Dirac Factor (`paper.tex:1475`) -/

/-- `paper.tex:1475` writes `W_G(x) δ^{(l)}(x - q_i)` instead of `W_C(x) δ^{(l)}(x - q_i)` in
the linear spectral transformation of a measure: when `l = 0` and `W_G(q) = 0`, multiplying the
Dirac mass at `q` by `W_G(x)` annihilates it, breaking both `IsLinearSpectralTransform` and the
Markov shift `1490`. -/
theorem erratum_1475_linearSpectral_dirac_factor :
    let μ : Measure ℝ := volume.restrict (Set.Ioo (-1 : ℝ) 1)
    let W_C : ℝ[X] := X - C 1
    let W_G : ℝ[X] := X - C 2
    have hdiv : ∀ p q : ℝ[X], Integrable (fun x : ℝ ↦ p.eval x * q.eval x / (x - 2)) μ :=
      fun p q ↦ (ContinuousOn.integrableOn_Icc (fun x hx ↦
        ((p.continuous.continuousAt.mul q.continuous.continuousAt).div
          (continuousAt_id.sub continuousAt_const) (by dsimp; linarith [hx.2])).continuousWithinAt)
        |>.mono_set Set.Ioo_subset_Icc_self)
    let B_bad : ℝ[X] →ₗ[ℝ] ℝ[X] →ₗ[ℝ] ℝ :=
      { toFun := fun P ↦
          { toFun := fun Q ↦
              (∫ x : ℝ, P.eval x * Q.eval x * W_C.eval x / W_G.eval x ∂μ) +
                1 * (P * W_G * Q).eval 2
            map_add' := fun Q₁ Q₂ ↦ by
              have h1 : Integrable
                  (fun x : ℝ ↦ P.eval x * Q₁.eval x * W_C.eval x / W_G.eval x) μ :=
                (hdiv (P * W_C) Q₁).congr (Eventually.of_forall fun x ↦ by
                  dsimp only [W_C, W_G]; simp only [eval_mul, eval_sub, eval_X, eval_C]; ring)
              have h2 : Integrable
                  (fun x : ℝ ↦ P.eval x * Q₂.eval x * W_C.eval x / W_G.eval x) μ :=
                (hdiv (P * W_C) Q₂).congr (Eventually.of_forall fun x ↦ by
                  dsimp only [W_C, W_G]; simp only [eval_mul, eval_sub, eval_X, eval_C]; ring)
              have hsum : (fun x : ℝ ↦ P.eval x * (Q₁ + Q₂).eval x * W_C.eval x / W_G.eval x) =
                  fun x ↦ P.eval x * Q₁.eval x * W_C.eval x / W_G.eval x +
                    P.eval x * Q₂.eval x * W_C.eval x / W_G.eval x := by
                ext x; rw [eval_add]; ring
              rw [hsum, integral_add h1 h2]
              simp only [eval_mul, eval_add]; ring
            map_smul' := fun c Q ↦ by
              have hsmul : (fun x : ℝ ↦ P.eval x * (c • Q).eval x * W_C.eval x / W_G.eval x) =
                  fun x ↦ c * (P.eval x * Q.eval x * W_C.eval x / W_G.eval x) := by
                ext x; rw [smul_eq_C_mul, eval_mul, eval_C]; ring
              rw [hsmul, integral_const_mul]
              simp only [RingHom.id_apply, smul_eq_mul, eval_mul, smul_eq_C_mul, eval_C]; ring }
        map_add' := fun P₁ P₂ ↦ LinearMap.ext fun Q ↦ by
          have h1 : Integrable
              (fun x : ℝ ↦ P₁.eval x * Q.eval x * W_C.eval x / W_G.eval x) μ :=
            (hdiv (P₁ * W_C) Q).congr (Eventually.of_forall fun x ↦ by
              dsimp only [W_C, W_G]; simp only [eval_mul, eval_sub, eval_X, eval_C]; ring)
          have h2 : Integrable
              (fun x : ℝ ↦ P₂.eval x * Q.eval x * W_C.eval x / W_G.eval x) μ :=
            (hdiv (P₂ * W_C) Q).congr (Eventually.of_forall fun x ↦ by
              dsimp only [W_C, W_G]; simp only [eval_mul, eval_sub, eval_X, eval_C]; ring)
          have hsum : (fun x : ℝ ↦ (P₁ + P₂).eval x * Q.eval x * W_C.eval x / W_G.eval x) =
              fun x ↦ P₁.eval x * Q.eval x * W_C.eval x / W_G.eval x +
                P₂.eval x * Q.eval x * W_C.eval x / W_G.eval x := by
            ext x; rw [eval_add]; ring
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
          rw [hsum, integral_add h1 h2]
          simp only [eval_mul, eval_add]; ring
        map_smul' := fun c P ↦ LinearMap.ext fun Q ↦ by
          have hsmul : (fun x : ℝ ↦ (c • P).eval x * Q.eval x * W_C.eval x / W_G.eval x) =
              fun x ↦ c * (P.eval x * Q.eval x * W_C.eval x / W_G.eval x) := by
            ext x; rw [smul_eq_C_mul, eval_mul, eval_C]; ring
          simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
            smul_eq_mul]
          rw [hsmul, integral_const_mul]
          simp only [eval_mul, smul_eq_C_mul, eval_C]; ring }
    IsFiniteMeasure μ ∧
      (2 : ℝ) ∉ Set.Icc (-1 : ℝ) 1 ∧
      (W_G.eval 2 = 0) ∧
      (∀ P Q : ℝ[X], (1 : ℝ) * (P * W_G * Q).eval 2 = 0) ∧
      (B_bad 1 1 ≠ (∫ x : ℝ, W_C.eval x / W_G.eval x ∂μ) + 1 * W_C.eval 2) := by
  intro μ W_C W_G hdiv B_bad
  have hfin : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  have hnot : (2 : ℝ) ∉ Set.Icc (-1 : ℝ) 1 := by simp
  have hW0 : W_G.eval 2 = 0 := by simp [W_G]
  have hdirac0 : ∀ P Q : ℝ[X], (1 : ℝ) * (P * W_G * Q).eval 2 = 0 := fun P Q ↦ by
    simp [eval_mul, hW0]
  refine ⟨hfin, hnot, hW0, hdirac0, ?_⟩
  change (∫ x : ℝ, (1 : ℝ[X]).eval x * (1 : ℝ[X]).eval x * W_C.eval x / W_G.eval x ∂μ) +
      1 * (1 * W_G * 1).eval 2 ≠ (∫ x : ℝ, W_C.eval x / W_G.eval x ∂μ) + 1 * W_C.eval 2
  have hzero : 1 * (1 * W_G * 1).eval 2 = 0 := hdirac0 1 1
  rw [hzero, add_zero]
  simp only [eval_one, one_mul, W_C, eval_sub, eval_X, eval_C]
  norm_num

/-! ### 6. General Christoffel `P_{2, n}` Kernel Index (`paper.tex:1644`) -/

private lemma legendre_integral_Ioo (p : ℝ[X]) :
    (jacobiPearsonWeight 0 0 (by norm_num) (by norm_num)).bilinearForm p 1 =
      ∫ x in (-1 : ℝ)..1, p.eval x := by
  rw [PearsonWeightData.bilinearForm_eq_setIntegral, jacobiPearsonWeight_lo,
    jacobiPearsonWeight_hi, pearsonDomain_coe_coe]
  have heq : ∫ x in Set.Ioo (-1 : ℝ) 1,
        p.eval x * (1 : ℝ[X]).eval x * (jacobiPearsonWeight 0 0 (by norm_num) (by norm_num)).u x =
      ∫ x in Set.Ioo (-1 : ℝ) 1, p.eval x := by
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    rw [jacobiPearsonWeight_u, ite_eq_left_iff.mpr fun h ↦ absurd hx h]
    simp
  rw [heq, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]

private lemma legendre_S₁_one_zero
    (d : GaussBorelData (jacobiPearsonWeight 0 0 (by norm_num) (by norm_num)).bilinearForm) :
    d.S₁ 1 0 = 0 := by
  have h01 := orthogonality_poly₁_monomial d (k := 1) (l := 0) (by norm_num)
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num), pow_zero, poly₁_one, map_add,
    LinearMap.add_apply, bilinear_C_left, legendre_integral_Ioo, legendre_integral_Ioo] at h01
  have hv1 : ∫ x in (-1 : ℝ)..1, (1 : ℝ[X]).eval x = 2 := by
    simp [intervalIntegral.integral_const]; norm_num
  have hv2 : ∫ x in (-1 : ℝ)..1, (X : ℝ[X]).eval x = 0 := by simp [integral_id]
  rw [hv1, hv2] at h01; linarith

private lemma jetVec_singleton (a : ℝ) (f : ℝ[X]) (j : Fin (totalMult [(a, 1)])) :
    jetVec [(a, 1)] f j = f.eval a := by
  rw [jetVec_cons]
  dsimp only [Function.comp_apply]
  have hj0 : (finSumFinEquiv (m := 1) (n := totalMult ([] : RootMultData ℝ))).symm
      (Fin.cast (totalMult_cons a 1 []) j) = Sum.inl 0 := by
    rw [Equiv.symm_apply_eq]
    ext
    have hj_lt : j.val < 1 := by
      have h := j.isLt
      simp only [totalMult_cons, totalMult_nil, add_zero] at h
      exact h
    simp [Nat.lt_one_iff.mp hj_lt]
  rw [hj0, Sum.elim_inl, Fin.val_zero, Polynomial.hasseDeriv_zero']

private lemma jetVec_pair (a : ℝ) (f : ℝ[X]) (j : Fin 2) :
    jetVec [(a, 2)] f (Fin.cast (by simp) j) = (Polynomial.hasseDeriv j.val f).eval a := by
  rw [jetVec_cons]
  dsimp only [Function.comp_apply]
  have hj : (finSumFinEquiv (m := 2) (n := totalMult ([] : RootMultData ℝ))).symm
      (Fin.cast (totalMult_cons a 2 []) (Fin.cast (by simp) j)) = Sum.inl j := by
    rw [Equiv.symm_apply_eq]
    ext
    simp
  rw [hj, Sum.elim_inl]

/-- `paper.tex:1644` prints kernel index `n - 1` instead of `n` in `\hat{P}_{2,n}(y)`: for the
Legendre weight on `(-1, 1)` (`jacobiPearsonWeight 0 0`) and `W_C(x) = x + 2` (`r = [(-2, 1)]`),
the `n = 1` polynomial evaluates at `y = 1` to `5 / 6`, whereas using `K₀` yields `-1 / 6`. -/
theorem erratum_1644_generalChristoffel_kernel_index :
    let w := jacobiPearsonWeight 0 0 (by norm_num) (by norm_num)
    let r : RootMultData ℝ := [(-2, 1)]
    let d := canonicalGaussBorel w.bilinearForm (jacobiPearsonWeight_isQuasiDefinite 0 0 _ _)
    ∃ d_hat : GaussBorelData (christoffelBilinearForm (nodalPoly r) w.bilinearForm),
      (poly₂ d_hat 1).eval 1 = (5 / 6 : ℝ) ∧
        -quasiDetLast (borderedMatrix (christoffelJetMatrix r d 1)
          (Pi.single ⟨0, by simp [r]⟩ (d.H 1)) (jetVec r (cdKernelX d 0 1)) 0) = -(1 / 6 : ℝ) ∧
        (poly₂ d_hat 1).eval 1 ≠
          -quasiDetLast (borderedMatrix (christoffelJetMatrix r d 1)
            (Pi.single ⟨0, by simp [r]⟩ (d.H 1)) (jetVec r (cdKernelX d 0 1)) 0) := by
  intro w r d
  have hW_eq : nodalPoly r = X + C 2 := by
    simp only [r, nodalPoly_cons, nodalPoly_nil, pow_one, mul_one, map_neg]; ring
  have hhat_pos : ∀ p : ℝ[X], p ≠ 0 →
      0 < christoffelBilinearForm (nodalPoly r) w.bilinearForm p p := by
    intro p hp
    have hlow : w.bilinearForm p p ≤ christoffelBilinearForm (nodalPoly r) w.bilinearForm p p := by
      rw [christoffelBilinearForm_apply, PearsonWeightData.bilinearForm_eq_setIntegral,
        PearsonWeightData.bilinearForm_eq_setIntegral, jacobiPearsonWeight_lo,
        jacobiPearsonWeight_hi, pearsonDomain_coe_coe]
      refine setIntegral_mono_on (w.hintegrable p p).integrableOn
        (w.hintegrable (p * nodalPoly r) p).integrableOn measurableSet_Ioo fun x hx ↦ ?_
      rw [hW_eq, eval_mul, eval_add, eval_X, eval_C]
      have hu : 0 ≤ w.u x := (jacobiPearsonWeight_hu_pos 0 0 (by norm_num) (by norm_num) x
        (by
          rw [jacobiPearsonWeight_lo, jacobiPearsonWeight_hi, pearsonDomain_coe_coe]
          exact hx)).le
      have hsq : 0 ≤ p.eval x * p.eval x * w.u x := mul_nonneg (mul_self_nonneg _) hu
      have hx2 : 1 ≤ x + 2 := by linarith [hx.1]
      nlinarith
    exact lt_of_lt_of_le (w.bilinearForm_self_pos (jacobiPearsonWeight_hu_pos 0 0 _ _) hp) hlow
  have hhat_symm : ∀ p q : ℝ[X],
      christoffelBilinearForm (nodalPoly r) w.bilinearForm p q =
        christoffelBilinearForm (nodalPoly r) w.bilinearForm q p := fun p q ↦ by
    simp only [christoffelBilinearForm_apply, PearsonWeightData.bilinearForm_apply]
    congr 1 with x; simp only [eval_mul]; ring
  let d_hat := canonicalGaussBorel _ (isQuasiDefinite_of_pos_symm hhat_symm hhat_pos)
  have hlhs : (poly₂ d_hat 1).eval 1 = (5 / 6 : ℝ) := by
    have hH0_hat : d_hat.H 0 = 4 := by
      have h00 := orthogonality_poly₁_monomial d_hat (k := 0) (l := 0) le_rfl
      rw [poly₁_zero, pow_zero, christoffelBilinearForm_apply, one_mul] at h00
      simp only [↓reduceIte] at h00
      have h00' : w.bilinearForm (X + C 2) 1 = d_hat.H 0 := by rw [← hW_eq]; exact h00
      rw [legendre_integral_Ioo] at h00'
      have hval : ∫ x in (-1 : ℝ)..1, (X + C 2 : ℝ[X]).eval x = 4 := by
        have : (fun x : ℝ ↦ (X + C 2 : ℝ[X]).eval x) = fun x ↦ x + 2 := by ext x; simp
        rw [this, intervalIntegral.integral_add
            ((by fun_prop : Continuous fun x : ℝ ↦ x).intervalIntegrable (-1) 1)
            ((by fun_prop : Continuous fun _ : ℝ ↦ (2 : ℝ)).intervalIntegrable (-1) 1),
          integral_id, intervalIntegral.integral_const]
        norm_num
      linarith
    have hX1 : d_hat.S₂ 1 0 = -(1 / 6 : ℝ) := by
      have h01 := orthogonality_monomial_poly₂ d_hat (k := 1) (l := 0) (by norm_num)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num), pow_zero, poly₂_one, map_add,
        bilinear_C_right, christoffelBilinearForm_apply, christoffelBilinearForm_apply,
        one_mul] at h01
      have h01' : w.bilinearForm (X + C 2) X +
          d_hat.S₂ 1 0 * w.bilinearForm (X + C 2) 1 = 0 := by
        rw [← hW_eq]; exact h01
      have hshift : w.bilinearForm (X + C 2) X = w.bilinearForm ((X + C 2) * X) 1 := by
        simp only [PearsonWeightData.bilinearForm_apply, eval_mul, eval_one, mul_one]
      rw [hshift, legendre_integral_Ioo, legendre_integral_Ioo] at h01'
      have hv1 : ∫ x in (-1 : ℝ)..1, (X + C 2 : ℝ[X]).eval x = 4 := by
        have : (fun x : ℝ ↦ (X + C 2 : ℝ[X]).eval x) = fun x ↦ x + 2 := by ext x; simp
        rw [this, intervalIntegral.integral_add
            ((by fun_prop : Continuous fun x : ℝ ↦ x).intervalIntegrable (-1) 1)
            ((by fun_prop : Continuous fun _ : ℝ ↦ (2 : ℝ)).intervalIntegrable (-1) 1),
          integral_id, intervalIntegral.integral_const]
        norm_num
      have hv2 : ∫ x in (-1 : ℝ)..1, ((X + C 2) * X : ℝ[X]).eval x = (2 / 3 : ℝ) := by
        have : (fun x : ℝ ↦ ((X + C 2) * X : ℝ[X]).eval x) = fun x ↦ x ^ 2 + 2 * x := by
          ext x; simp; ring
        rw [this, intervalIntegral.integral_add
            ((by fun_prop : Continuous fun x : ℝ ↦ x ^ 2).intervalIntegrable (-1) 1)
            ((by fun_prop : Continuous fun x : ℝ ↦ 2 * x).intervalIntegrable (-1) 1),
          integral_pow,
          show (∫ x in (-1 : ℝ)..1, (2 : ℝ) * x) = 2 * ∫ x in (-1 : ℝ)..1, x from
            intervalIntegral.integral_const_mul 2 _,
          integral_id]
        norm_num
      rw [hv1, hv2] at h01'
      linarith
    rw [poly₂_one, hX1]
    simp; norm_num
  have hrhs : -quasiDetLast (borderedMatrix (christoffelJetMatrix r d 1)
      (Pi.single ⟨0, by simp [r]⟩ (d.H 1)) (jetVec r (cdKernelX d 0 1)) 0) = -(1 / 6 : ℝ) := by
    have hH0 : d.H 0 = 2 := by
      have h00 := orthogonality_poly₁_monomial d (k := 0) (l := 0) le_rfl
      rw [poly₁_zero, pow_zero, legendre_integral_Ioo] at h00
      simp only [↓reduceIte, eval_one, intervalIntegral.integral_const, smul_eq_mul] at h00
      linarith
    have hS10 : d.S₁ 1 0 = 0 := legendre_S₁_one_zero d
    have hP1_1 : poly₁ d 1 = X := by
      rw [poly₁_one, hS10, C_0, add_zero]
    have hH1 : d.H 1 = (2 / 3 : ℝ) := by
      have h11 := orthogonality_poly₁_monomial d (k := 1) (l := 1) le_rfl
      rw [hP1_1, pow_one, PearsonWeightData.bilinearForm_eq_setIntegral, jacobiPearsonWeight_lo,
        jacobiPearsonWeight_hi, pearsonDomain_coe_coe] at h11
      simp only [↓reduceIte] at h11
      have heq : ∫ x in Set.Ioo (-1 : ℝ) 1, (X : ℝ[X]).eval x * (X : ℝ[X]).eval x * w.u x =
          ∫ x in (-1 : ℝ)..1, x ^ 2 := by
        have hsub : ∫ x in Set.Ioo (-1 : ℝ) 1, (X : ℝ[X]).eval x * (X : ℝ[X]).eval x * w.u x =
            ∫ x in Set.Ioo (-1 : ℝ) 1, x ^ 2 := by
          refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
          dsimp only [w]
          rw [jacobiPearsonWeight_u, ite_eq_left_iff.mpr fun h ↦ absurd hx h]
          simp; ring
        rw [hsub, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      rw [heq, integral_pow] at h11
      linarith
    have hP2_0 : poly₂ d 0 = 1 := poly₂_zero d
    have hcd0 : cdKernelX d 0 1 = C (1 / 2 : ℝ) := by
      rw [cdKernelX_def, range_one, sum_singleton, hP2_0, eval_one, one_mul, hH0, poly₁_zero,
        mul_one]
      norm_num
    let i₀ : Fin (totalMult r) := ⟨0, by simp [r]⟩
    have huniv : (Finset.univ : Finset (Fin (totalMult r))) = {i₀} := by
      ext i
      have hi : i.val = 0 := by have hlt := i.isLt; simp [r] at hlt; omega
      simp [Fin.ext_iff, i₀, hi]
    have hjet_M : ∀ i j : Fin (totalMult r), christoffelJetMatrix r d 1 i j = -2 := fun i j ↦ by
      have hi : i.val = 0 := by have hlt := i.isLt; simp [r] at hlt; omega
      rw [christoffelJetMatrix_apply, hi, Nat.add_zero, hP1_1, jetVec_singleton, eval_X]
    have hjet_c : ∀ j : Fin (totalMult r), jetVec r (cdKernelX d 0 1) j = (1 / 2 : ℝ) := fun j ↦ by
      rw [hcd0, jetVec_singleton, eval_C]
    have hinv_eq : (christoffelJetMatrix r d 1)⁻¹ =
        (-(1 / 2 : ℝ)) • (1 : Matrix (Fin (totalMult r)) (Fin (totalMult r)) ℝ) := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j
      have hi : i = i₀ := Fin.ext (by have hlt := i.isLt; simp [r] at hlt; omega)
      have hj : j = i₀ := Fin.ext (by have hlt := j.isLt; simp [r] at hlt; omega)
      subst hi hj
      rw [Matrix.mul_apply, huniv, sum_singleton, hjet_M i₀ i₀]
      simp
    rw [quasiDetLast_def, borderedMatrix_submatrix_castSucc, borderedMatrix_last_last,
      huniv, sum_singleton, sum_singleton, borderedMatrix_last_castSucc,
      borderedMatrix_castSucc_last, hinv_eq, hjet_c i₀, Pi.single_eq_same, hH1]
    simp
    norm_num
  refine ⟨d_hat, hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]; norm_num

/-! ### 7. Geronimus `H_n` Quasi-Det & `\mathcal{W}` Triangularity (`paper.tex:1772, 1857`) -/

/-- `paper.tex:1772` prints `H_n` instead of `H_{n-1}` in the top-right entry of the bordered
quasi-determinant for `\check{H}_n`: on the Legendre weight on `(-1, 1)` (`H_0 = 2`,
`H_1 = 2 / 3`) with `W_G(x) = x + 2` (`a = -2`, `ξ = 0`), the formula with `H_1` gives
`1 / 3` of the actual `\check{H}_1`. -/
theorem erratum_1772_geronimus_normSq_quasiDet :
    let w := jacobiPearsonWeight 0 0 (by norm_num) (by norm_num)
    let d := canonicalGaussBorel w.bilinearForm (jacobiPearsonWeight_isQuasiDefinite 0 0 _ _)
    let B_check : ℝ[X] →ₗ[ℝ] ℝ[X] →ₗ[ℝ] ℝ :=
      { toFun := fun P ↦
          { toFun := fun Q ↦ ∫ x in Set.Ioo (-1 : ℝ) 1, P.eval x * Q.eval x / (x + 2)
            map_add' := fun Q₁ Q₂ ↦ by
              have hi : ∀ Q : ℝ[X], IntegrableOn (fun x : ℝ ↦ P.eval x * Q.eval x / (x + 2))
                  (Set.Ioo (-1 : ℝ) 1) volume := fun Q ↦
                ContinuousOn.integrableOn_Icc (fun x hx ↦
                  ((P.continuous.continuousAt.mul Q.continuous.continuousAt).div
                    (continuousAt_id.add continuousAt_const)
                    (by dsimp; linarith [hx.1])).continuousWithinAt)
                  |>.mono_set Set.Ioo_subset_Icc_self
              have hsum : (fun x : ℝ ↦ P.eval x * (Q₁ + Q₂).eval x / (x + 2)) =
                  fun x ↦ P.eval x * Q₁.eval x / (x + 2) + P.eval x * Q₂.eval x / (x + 2) := by
                ext x; rw [eval_add]; ring
              rw [hsum, integral_add (hi Q₁) (hi Q₂)]
            map_smul' := fun c Q ↦ by
              have hsmul : (fun x : ℝ ↦ P.eval x * (c • Q).eval x / (x + 2)) =
                  fun x ↦ c * (P.eval x * Q.eval x / (x + 2)) := by
                ext x; rw [smul_eq_C_mul, eval_mul, eval_C]; ring
              rw [hsmul, integral_const_mul]; rfl }
        map_add' := fun P₁ P₂ ↦ LinearMap.ext fun Q ↦ by
          have hi : ∀ P : ℝ[X], IntegrableOn (fun x : ℝ ↦ P.eval x * Q.eval x / (x + 2))
              (Set.Ioo (-1 : ℝ) 1) volume := fun P ↦
            ContinuousOn.integrableOn_Icc (fun x hx ↦
              ((P.continuous.continuousAt.mul Q.continuous.continuousAt).div
                (continuousAt_id.add continuousAt_const)
                (by dsimp; linarith [hx.1])).continuousWithinAt)
              |>.mono_set Set.Ioo_subset_Icc_self
          have hsum : (fun x : ℝ ↦ (P₁ + P₂).eval x * Q.eval x / (x + 2)) =
              fun x ↦ P₁.eval x * Q.eval x / (x + 2) + P₂.eval x * Q.eval x / (x + 2) := by
            ext x; rw [eval_add]; ring
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, hsum,
            integral_add (hi P₁) (hi P₂)]
        map_smul' := fun c P ↦ LinearMap.ext fun Q ↦ by
          have hsmul : (fun x : ℝ ↦ (c • P).eval x * Q.eval x / (x + 2)) =
              fun x ↦ c * (P.eval x * Q.eval x / (x + 2)) := by
            ext x; rw [smul_eq_C_mul, eval_mul, eval_C]; ring
          simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
            smul_eq_mul, hsmul, integral_const_mul] }
    let c₀ : ℝ := ∫ x in Set.Ioo (-1 : ℝ) 1, (-(2 : ℝ) - x)⁻¹
    let c₁ : ℝ := ∫ x in Set.Ioo (-1 : ℝ) 1, x * (-(2 : ℝ) - x)⁻¹
    ∃ d_check : GaussBorelData B_check,
      (∀ P Q : ℝ[X], B_check P (Q * (X - C (-2 : ℝ))) = w.bilinearForm P Q) ∧
        d_check.H 1 = quasiDetLast !![c₀, d.H 0; c₁, 0] ∧
        d_check.H 1 ≠ quasiDetLast !![c₀, d.H 1; c₁, 0] := by
  intro w d B_check c₀ c₁
  have hcheck_pos : ∀ p : ℝ[X], p ≠ 0 → 0 < B_check p p := fun p hp ↦ by
    have hlow : (1 / 3 : ℝ) * w.bilinearForm p p ≤ B_check p p := by
      rw [PearsonWeightData.bilinearForm_eq_setIntegral, jacobiPearsonWeight_lo,
        jacobiPearsonWeight_hi, pearsonDomain_coe_coe, ← integral_const_mul]
      refine setIntegral_mono_on ((w.hintegrable p p).const_mul (1 / 3 : ℝ)).integrableOn
        (ContinuousOn.integrableOn_Icc (fun x hx ↦
          ((p.continuous.continuousAt.mul p.continuous.continuousAt).div
            (continuousAt_id.add continuousAt_const)
            (by dsimp; linarith [hx.1])).continuousWithinAt)
          |>.mono_set Set.Ioo_subset_Icc_self) measurableSet_Ioo fun x hx ↦ ?_
      have hu : w.u x = 1 := by
        dsimp only [w]; rw [jacobiPearsonWeight_u, ite_eq_left_iff.mpr fun h ↦ absurd hx h]; simp
      rw [hu, mul_one]
      have hx3 : x + 2 ≤ 3 := by linarith [hx.2]
      have hx2_pos : 0 < x + 2 := by linarith [hx.1]
      have hsq : 0 ≤ p.eval x * p.eval x := mul_self_nonneg _
      rw [mul_comm (1 / 3 : ℝ), div_eq_mul_inv, div_eq_mul_inv, one_mul]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hx2_pos hx3) hsq
    have hwp := w.bilinearForm_self_pos (jacobiPearsonWeight_hu_pos 0 0 _ _) hp
    linarith
  have hcheck_symm : ∀ p q : ℝ[X], B_check p q = B_check q p := fun p q ↦ by
    simp only [B_check, LinearMap.coe_mk, AddHom.coe_mk]
    congr 1 with x; ring
  let d_check := canonicalGaussBorel _ (isQuasiDefinite_of_pos_symm hcheck_symm hcheck_pos)
  have hgeron : ∀ P Q : ℝ[X], B_check P (Q * (X - C (-2 : ℝ))) = w.bilinearForm P Q := by
    intro P Q
    rw [PearsonWeightData.bilinearForm_eq_setIntegral, jacobiPearsonWeight_lo,
      jacobiPearsonWeight_hi, pearsonDomain_coe_coe]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hne : x + 2 ≠ 0 := by linarith [hx.1]
    have hu : w.u x = 1 := by
      dsimp only [w]; rw [jacobiPearsonWeight_u, ite_eq_left_iff.mpr fun h ↦ absurd hx h]; simp
    simp only [eval_mul, eval_sub, eval_X, eval_C, hu, mul_one]
    field_simp; ring
  have hH0 : d.H 0 = 2 := by
    have h00 := orthogonality_poly₁_monomial d (k := 0) (l := 0) le_rfl
    rw [poly₁_zero, pow_zero, legendre_integral_Ioo] at h00
    simp only [↓reduceIte, eval_one, intervalIntegral.integral_const, smul_eq_mul] at h00; linarith
  have hS10 : d.S₁ 1 0 = 0 := legendre_S₁_one_zero d
  have hH1 : d.H 1 = (2 / 3 : ℝ) := by
    have h11 := orthogonality_poly₁_monomial d (k := 1) (l := 1) le_rfl
    rw [poly₁_one, hS10, C_0, add_zero, pow_one,
      PearsonWeightData.bilinearForm_eq_setIntegral, jacobiPearsonWeight_lo,
      jacobiPearsonWeight_hi, pearsonDomain_coe_coe] at h11
    simp only [↓reduceIte] at h11
    have heq : ∫ x in Set.Ioo (-1 : ℝ) 1, (X : ℝ[X]).eval x * (X : ℝ[X]).eval x * w.u x =
        ∫ x in (-1 : ℝ)..1, x ^ 2 := by
      have hsub : ∫ x in Set.Ioo (-1 : ℝ) 1, (X : ℝ[X]).eval x * (X : ℝ[X]).eval x * w.u x =
          ∫ x in Set.Ioo (-1 : ℝ) 1, x ^ 2 := by
        refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
        dsimp only [w]; rw [jacobiPearsonWeight_u, ite_eq_left_iff.mpr fun h ↦ absurd hx h]
        simp; ring
      rw [hsub, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    rw [heq, integral_pow] at h11; linarith
  have hB11_pos : 0 < B_check 1 1 := hcheck_pos 1 one_ne_zero
  have hc0_eq : c₀ = -B_check 1 1 := by
    dsimp only [c₀, B_check, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hne : x + 2 ≠ 0 := by linarith [hx.1]
    have hne2 : -(2 : ℝ) - x ≠ 0 := by linarith [hx.1]
    simp only [eval_one, mul_one]; field_simp; ring
  have hc0_ne : c₀ ≠ 0 := by rw [hc0_eq]; linarith
  have hc1_eq : c₁ = -B_check X 1 := by
    dsimp only [c₁, B_check, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hne : x + 2 ≠ 0 := by linarith [hx.1]
    have hne2 : -(2 : ℝ) - x ≠ 0 := by linarith [hx.1]
    simp only [eval_X, eval_one, mul_one]; field_simp; ring
  have h10 : B_check (poly₁ d_check 1) 1 = 0 := by
    have h := orthogonality_poly₁_monomial d_check (k := 1) (l := 0) (by norm_num)
    rw [pow_zero, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by norm_num)] at h
    exact h
  have h11 : B_check (poly₁ d_check 1) X = d_check.H 1 := by
    have h := orthogonality_poly₁_monomial d_check (k := 1) (l := 1) le_rfl
    rw [pow_one] at h
    simpa only [↓reduceIte] using h
  have hS1c : d_check.S₁ 1 0 = -c₁ / c₀ := by
    have heq : B_check X 1 + d_check.S₁ 1 0 * B_check 1 1 = 0 := by
      rw [← h10, poly₁_one, map_add, LinearMap.add_apply, bilinear_C_left]
    rw [hc1_eq, hc0_eq]
    have hd : -B_check 1 1 ≠ 0 := by linarith
    field_simp [hd]; linarith
  have hHc_eq : d_check.H 1 = 2 * d_check.S₁ 1 0 := by
    have h := hgeron (poly₁ d_check 1) 1
    rw [one_mul, show X - C (-2 : ℝ) = X + C 2 by simp [map_neg], map_add,
      bilinear_C_right, h10, mul_zero, add_zero, h11] at h
    rw [h, poly₁_one, map_add, LinearMap.add_apply, bilinear_C_left,
      legendre_integral_Ioo, legendre_integral_Ioo]
    have hv1 : ∫ x in (-1 : ℝ)..1, (X : ℝ[X]).eval x = 0 := by simp [integral_id]
    have hv2 : ∫ x in (-1 : ℝ)..1, (1 : ℝ[X]).eval x = 2 := by
      simp [intervalIntegral.integral_const]; norm_num
    rw [hv1, hv2]; ring
  have hq : ∀ r : ℝ, quasiDetLast !![c₀, r; c₁, 0] = -c₁ * c₀⁻¹ * r := fun r ↦ by
    rw [quasiDetLast_def]
    simp only [Fin.sum_univ_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Fin.last]
    have hsub : Matrix.submatrix !![c₀, r; c₁, 0] Fin.castSucc Fin.castSucc = !![c₀] := by
      ext a b; fin_cases a; fin_cases b; rfl
    rw [hsub, Matrix.inv_def, Matrix.det_fin_one, Matrix.adjugate_fin_one]
    simp
  have hgood : d_check.H 1 = quasiDetLast !![c₀, d.H 0; c₁, 0] := by
    rw [hq, hHc_eq, hS1c, hH0]
    field_simp [hc0_ne]
  refine ⟨d_check, hgeron, hgood, ?_⟩
  rw [hgood, hq, hq, hH0, hH1]
  have hne0 : -c₁ * c₀⁻¹ ≠ 0 := by
    intro hz
    have hH1z : d_check.H 1 = 0 := by rw [hgood, hq, hz, zero_mul]
    exact d_check.hH 1 hH1z
  intro heq
  have : (2 : ℝ) = 2 / 3 := mul_left_cancel₀ hne0 heq
  norm_num at this

/-! ### 8. Additional Compiled Discrepancies (`paper.tex:389-390, 615, 666, 880-883, 1338, 1409`) -/

/-- `paper.tex:389-390` starts the Gram matrix expansion sums at `k = 1, l = 1` instead of `0`,
omitting the constant terms: on the Legendre weight for `P = Q = X + 1`, `B P Q = 8 / 3`, whereas
the `1..1` sum captures only `gramMatrix B 1 1 = 2 / 3`. -/
theorem erratum_389_gram_expansion_zero_index :
    let w := jacobiPearsonWeight 0 0 (by norm_num) (by norm_num)
    let B := w.bilinearForm
    let P : ℝ[X] := X + 1
    let Q : ℝ[X] := X + 1
    B P Q = (8 / 3 : ℝ) ∧
      (∑ k ∈ Finset.Icc 1 P.natDegree, ∑ l ∈ Finset.Icc 1 Q.natDegree,
        P.coeff k * gramMatrix B k l * Q.coeff l) = (2 / 3 : ℝ) ∧
      B P Q ≠
        ∑ k ∈ Finset.Icc 1 P.natDegree, ∑ l ∈ Finset.Icc 1 Q.natDegree,
          P.coeff k * gramMatrix B k l * Q.coeff l := by
  intro w B P Q
  have hP_deg : P.natDegree = 1 := by simp [P]
  have hQ_deg : Q.natDegree = 1 := by simp [Q]
  have hB_sq : ∀ R : ℝ[X], B R R = ∫ x in (-1 : ℝ)..1, (R.eval x) ^ 2 := fun R ↦ by
    have h1 : B R R = w.bilinearForm (R * R) 1 := by
      simp only [B, PearsonWeightData.bilinearForm_apply, eval_mul, eval_one, mul_one]
    rw [h1]
    have hL : w.bilinearForm (R * R) 1 = ∫ x in (-1 : ℝ)..1, (R * R).eval x :=
      legendre_integral_Ioo (R * R)
    rw [hL]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp [eval_mul, sq]
  have hBPQ : B P Q = (8 / 3 : ℝ) := by
    change B P P = (8 / 3 : ℝ)
    rw [hB_sq]
    have heq : (fun x : ℝ ↦ (P.eval x) ^ 2) = fun x : ℝ ↦ x ^ 2 + 2 * x + 1 := by
      ext x; simp [P]; ring
    rw [heq,
      intervalIntegral.integral_add
        ((by fun_prop : Continuous fun x : ℝ ↦ x ^ 2 + 2 * x).intervalIntegrable (-1) 1)
        ((by fun_prop : Continuous fun _ : ℝ ↦ (1 : ℝ)).intervalIntegrable (-1) 1),
      intervalIntegral.integral_add
        ((by fun_prop : Continuous fun x : ℝ ↦ x ^ 2).intervalIntegrable (-1) 1)
        ((by fun_prop : Continuous fun x : ℝ ↦ 2 * x).intervalIntegrable (-1) 1),
      integral_pow,
      show (∫ x in (-1 : ℝ)..1, (2 : ℝ) * x) = 2 * ∫ x in (-1 : ℝ)..1, x from
        intervalIntegral.integral_const_mul 2 _,
      integral_id, intervalIntegral.integral_const]
    norm_num
  have hG11 : gramMatrix B 1 1 = (2 / 3 : ℝ) := by
    rw [gramMatrix_apply, pow_one, hB_sq]
    have heq : (fun x : ℝ ↦ ((X : ℝ[X]).eval x) ^ 2) = fun x : ℝ ↦ x ^ 2 := by ext x; simp
    rw [heq, integral_pow]; norm_num
  have hsum : (∑ k ∈ Finset.Icc 1 P.natDegree, ∑ l ∈ Finset.Icc 1 Q.natDegree,
      P.coeff k * gramMatrix B k l * Q.coeff l) = (2 / 3 : ℝ) := by
    change (∑ k ∈ Finset.Icc 1 P.natDegree, ∑ l ∈ Finset.Icc 1 P.natDegree,
      P.coeff k * gramMatrix B k l * P.coeff l) = (2 / 3 : ℝ)
    rw [hP_deg, Finset.Icc_self, sum_singleton, sum_singleton]
    have hcoeff : P.coeff 1 = 1 := by simp [P, coeff_one]
    rw [hcoeff, hG11]; ring
  refine ⟨hBPQ, hsum, ?_⟩
  rw [hBPQ, hsum]; norm_num

/-- `paper.tex:615` prints `(A_{1,3}, A_{2,3}, \boxed{A_{3,3}})` in the bottom row of
`\Theta_{\{1,2\}}(A)` instead of `(A_{3,1}, A_{3,2}, \boxed{A_{3,3}})` (`paper.tex:609`): on
the invertible non-symmetric `3 × 3` matrix `!![1, 0, 1; 0, 1, 0; 0, 0, 1]`, the true
quasi-determinant is `1`, whereas replacing the bottom-left block `(A_{3,1}, A_{3,2})` by
`(A_{1,3}, A_{2,3})` yields `0`. -/
theorem erratum_615_quasidet_bottom_row :
    let A : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ :=
      Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (fun i _ ↦ if i = 0 then 1 else 0) 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let A_paper : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ :=
      Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (fun i _ ↦ if i = 0 then 1 else 0)
        (fun _ j ↦ if j = 0 then 1 else 0) (1 : Matrix (Fin 1) (Fin 1) ℝ)
    IsUnit (A.submatrix Sum.inl Sum.inl) ∧
      (quasiDet₁ A) 0 0 = 1 ∧
      (quasiDet₁ A_paper) 0 0 = 0 ∧
      quasiDet₁ A ≠ quasiDet₁ A_paper := by
  intro A A_paper
  have hA11 : A.submatrix Sum.inl Sum.inl = 1 := by ext i j; rfl
  have hA22 : A.submatrix Sum.inr Sum.inr = 1 := by ext i j; rfl
  have hA21 : A.submatrix Sum.inr Sum.inl = 0 := by ext i j; rfl
  have hA11p : A_paper.submatrix Sum.inl Sum.inl = 1 := by ext i j; rfl
  have hA22p : A_paper.submatrix Sum.inr Sum.inr = 1 := by ext i j; rfl
  have hA12p : A_paper.submatrix Sum.inl Sum.inr = fun i _ ↦ if i = 0 then 1 else 0 := by
    ext i j; rfl
  have hA21p : A_paper.submatrix Sum.inr Sum.inl = fun _ j ↦ if j = 0 then 1 else 0 := by
    ext i j; rfl
  have hQ : (quasiDet₁ A) 0 0 = 1 := by
    rw [quasiDet₁_def, hA22, hA21, hA11, Matrix.zero_mul, Matrix.zero_mul, sub_zero,
      Matrix.one_apply_eq]
  have hQp : (quasiDet₁ A_paper) 0 0 = 0 := by
    rw [quasiDet₁_def, hA22p, hA11p, inv_one, Matrix.mul_one, Matrix.sub_apply, Matrix.mul_apply,
      Fin.sum_univ_two, hA12p, hA21p]
    simp [Matrix.one_apply_eq]
  refine ⟨by rw [hA11]; exact isUnit_one, hQ, hQp, fun h ↦ ?_⟩
  have h0 := congrFun (congrFun h 0) 0
  rw [hQ, hQp] at h0; norm_num at h0

private lemma diagPlus12_sum_range_eq (P Q : ℝ[X]) {N : ℕ} (hN : P.natDegree < N) :
    (∑ i ∈ range N, P.coeff i * Q.coeff i) = ∑ i ∈ range (P.natDegree + 1), P.coeff i * Q.coeff i :=
  (Finset.sum_subset (range_mono hN) fun i _ hni ↦ by
    rw [mem_range] at hni; rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]).symm

private def diagPlus12Form : ℝ[X] →ₗ[ℝ] ℝ[X] →ₗ[ℝ] ℝ where
  toFun P :=
    { toFun := fun Q ↦
        (∑ i ∈ range (P.natDegree + 1), P.coeff i * Q.coeff i) + P.coeff 1 * Q.coeff 2
      map_add' := fun Q₁ Q₂ ↦ by
        simp only [coeff_add, mul_add, sum_add_distrib]; ring
      map_smul' := fun c Q ↦ by
        simp only [smul_eq_C_mul, coeff_C_mul, RingHom.id_apply, smul_eq_mul]
        have hmul : (∑ i ∈ range (P.natDegree + 1), P.coeff i * (c * Q.coeff i)) =
            c * ∑ i ∈ range (P.natDegree + 1), P.coeff i * Q.coeff i := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
        rw [hmul]; ring }
  map_add' P₁ P₂ := LinearMap.ext fun Q ↦ by
    let N := max P₁.natDegree P₂.natDegree + 1
    have h12 : (P₁ + P₂).natDegree < N := Nat.lt_succ_of_le (natDegree_add_le P₁ P₂)
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    rw [← diagPlus12_sum_range_eq (P₁ + P₂) Q (N := N) h12,
      ← diagPlus12_sum_range_eq P₁ Q (N := N) (Nat.lt_succ_of_le (le_max_left _ _)),
      ← diagPlus12_sum_range_eq P₂ Q (N := N) (Nat.lt_succ_of_le (le_max_right _ _))]
    simp only [coeff_add, add_mul, sum_add_distrib]; ring
  map_smul' c P := LinearMap.ext fun Q ↦ by
    let N := max (c • P).natDegree P.natDegree + 1
    simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [← diagPlus12_sum_range_eq (c • P) Q (N := N) (Nat.lt_succ_of_le (le_max_left _ _)),
      ← diagPlus12_sum_range_eq P Q (N := N) (Nat.lt_succ_of_le (le_max_right _ _))]
    have hmul : (∑ i ∈ range N, (c • P).coeff i * Q.coeff i) =
        c * ∑ i ∈ range N, P.coeff i * Q.coeff i := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ ↦ by rw [smul_eq_C_mul, coeff_C_mul, mul_assoc]
    rw [hmul, smul_eq_C_mul, coeff_C_mul]; ring

/-- `paper.tex:666` prints `G_{k, k-1}` instead of `G_{k-1, k}` as the bottom entry of the last
column of the bordered quasi-determinant for `P_{2, k}(x)`: on the quasi-definite non-symmetric
bilinear form with Gram matrix `G_{k,l} = δ_{k,l} + δ_{k,1} δ_{l,2}`, `(poly₂ d 2).eval 1 = 0`,
whereas using `G_{2, 1}` gives `1 ≠ 0`. -/
theorem erratum_666_borderedPoly2_index_swap :
    ∃ (B : ℝ[X] →ₗ[ℝ] ℝ[X] →ₗ[ℝ] ℝ) (hB : IsQuasiDefinite B),
      let d := canonicalGaussBorel B hB
      let M_paper : Matrix (Fin 3) (Fin 3) ℝ :=
        !![gramMatrix B 0 0, gramMatrix B 0 1, gramMatrix B 0 2;
           gramMatrix B 1 0, gramMatrix B 1 1, gramMatrix B 2 1;
           (1 : ℝ), 1, 1]
      gramMatrix B 1 2 ≠ gramMatrix B 2 1 ∧
        (poly₂ d 2).eval 1 = 0 ∧
        quasiDetLast M_paper = 1 ∧
        quasiDetLast M_paper ≠ (poly₂ d 2).eval 1 := by
  have hB : ∀ k l : ℕ, diagPlus12Form (X ^ k) (X ^ l) =
      if k = l then 1 else if k = 1 ∧ l = 2 then 1 else 0 := fun k l ↦ by
    simp only [diagPlus12Form, LinearMap.coe_mk, AddHom.coe_mk, natDegree_X_pow]
    rw [sum_eq_single k (fun i _ hik ↦ by simp [coeff_X_pow, hik]) (by simp)]
    simp only [coeff_X_pow_self, one_mul, coeff_X_pow]
    by_cases hkl : k = l
    · subst hkl
      by_cases hk1 : k = 1
      · subst hk1; norm_num
      · simp [Ne.symm hk1]
    · by_cases hk1 : k = 1
      · subst hk1
        by_cases hl2 : l = 2
        · subst hl2; norm_num
        · simp [hkl, hl2, Ne.symm hl2]
      · simp [hkl, hk1, Ne.symm hk1]
  have hG : ∀ k l : ℕ, gramMatrix diagPlus12Form k l =
      if k = l then 1 else if k = 1 ∧ l = 2 then 1 else 0 := fun k l ↦ by
    rw [gramMatrix_apply]; exact hB k l
  have hqd : IsQuasiDefinite diagPlus12Form := by
    rw [isQuasiDefinite_iff]; intro N
    have hU : IsFinUnitUpper (Matrix.leadingPrincipal (gramMatrix diagPlus12Form) N) :=
      (isFinUnitUpper_iff _).mpr ⟨fun i j hji ↦ by
        simp only [Matrix.leadingPrincipal_apply, hG]
        have h1 : (i : ℕ) ≠ j := Nat.ne_of_gt hji
        have h2 : ¬ ((i : ℕ) = 1 ∧ (j : ℕ) = 2) := fun ⟨hi, hj⟩ ↦ by
          have : j.val < i.val := hji; omega
        simp [h1, h2], fun i ↦ by simp only [Matrix.leadingPrincipal_apply, hG, ↓reduceIte]⟩
    rw [det_of_finUnitUpper hU]; exact one_ne_zero
  let d := canonicalGaussBorel diagPlus12Form hqd
  let M_paper : Matrix (Fin 3) (Fin 3) ℝ :=
    !![gramMatrix diagPlus12Form 0 0, gramMatrix diagPlus12Form 0 1, gramMatrix diagPlus12Form 0 2;
       gramMatrix diagPlus12Form 1 0, gramMatrix diagPlus12Form 1 1, gramMatrix diagPlus12Form 2 1;
       (1 : ℝ), 1, 1]
  have hP2 : (poly₂ d 2).eval 1 = 0 := by
    rw [poly₂_eq_quasiDetLast d 2 1, quasiDetLast_def]
    have hsub : Matrix.submatrix (borderedPoly₂Mat diagPlus12Form 2 1) Fin.castSucc Fin.castSucc =
        (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j
      rw [Matrix.submatrix_apply, borderedPoly₂Mat_def]
      dsimp only
      rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc, hG]
      fin_cases i <;> fin_cases j <;> simp
    rw [hsub, inv_one]
    simp only [borderedPoly₂Mat_def, Fin.lastCases_last, Fin.lastCases_castSucc, hG]
    simp [Fin.sum_univ_two]
  have hMp_eq : M_paper = !![(1 : ℝ), 0, 0; 0, 1, 0; 1, 1, 1] := by
    dsimp only [M_paper]
    rw [hG 0 0, hG 0 1, hG 0 2, hG 1 0, hG 1 1, hG 2 1]
    norm_num
  have hMp : quasiDetLast M_paper = 1 := by
    rw [hMp_eq, quasiDetLast_def]
    have hsub : Matrix.submatrix !![(1 : ℝ), 0, 0; 0, 1, 0; 1, 1, 1]
        Fin.castSucc Fin.castSucc = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hsub, inv_one]
    simp [Fin.sum_univ_two]
  refine ⟨diagPlus12Form, hqd, ?_, hP2, hMp, ?_⟩
  · rw [hG 1 2, hG 2 1]; norm_num
  · rw [hMp, hP2]; norm_num

/-- `paper.tex:880-883` asserts `\langle K_n(x, z), \sum_{j=0}^m \lambda_j P_{2, j}(y) \rangle
= \sum_{j=0}^n \lambda_j P_{2, j}(z)` for every `m ∈ ℕ` instead of summing to `min n m`: on the
Legendre weight with `n = 1, m = 0, λ_0 = λ_1 = 1, z = 1`, the true pairing equals `1 ≠ 2`. -/
theorem erratum_880_cdKernel_proj_upper_limit :
    let w := jacobiPearsonWeight 0 0 (by norm_num) (by norm_num)
    let d := canonicalGaussBorel w.bilinearForm (jacobiPearsonWeight_isQuasiDefinite 0 0 _ _)
    let c : ℕ → ℝ := fun _ ↦ 1
    w.bilinearForm (cdKernelX d 1 1) (∑ j ∈ range 1, C (c j) * poly₂ d j) = 1 ∧
      (∑ j ∈ range 2, c j * (poly₂ d j).eval 1) = 2 ∧
      w.bilinearForm (cdKernelX d 1 1) (∑ j ∈ range 1, C (c j) * poly₂ d j) ≠
        ∑ j ∈ range 2, c j * (poly₂ d j).eval 1 := by
  intro w d c
  have hsymmG : (gramMatrix w.bilinearForm : Matrix ℕ ℕ ℝ)ᵀ = gramMatrix w.bilinearForm := by
    ext i j
    change gramMatrix w.bilinearForm j i = gramMatrix w.bilinearForm i j
    simp only [gramMatrix_apply]
    exact w.bilinearForm_symm _ _
  have hS : d.S₁ = d.S₂ :=
    gaussBorel_symm_eq (jacobiPearsonWeight_isQuasiDefinite 0 0 _ _) d hsymmG
  have hS10 : d.S₁ 1 0 = 0 := legendre_S₁_one_zero d
  have hP2_1 : poly₂ d 1 = X := by rw [poly₂_one, ← hS, hS10, C_0, add_zero]
  have hproj : w.bilinearForm (cdKernelX d 1 1) (∑ j ∈ range 1, C (c j) * poly₂ d j) = 1 := by
    rw [cdKernel_proj_right d 1 0 c 1]
    simp [c, poly₂_zero]
  have hrhs : (∑ j ∈ range 2, c j * (poly₂ d j).eval 1) = 2 := by
    rw [sum_range_succ, sum_range_one, poly₂_zero, hP2_1]
    simp [c]; norm_num
  refine ⟨hproj, hrhs, ?_⟩
  rw [hproj, hrhs]; norm_num

/-- `paper.tex:1338, 1341` express `(H_{α,β})_0` via the Gamma denominator
`(α + β + 1) Γ(α + β + 1)`: at the valid Chebyshev parameters `α = β = -1 / 2`
(`-1 < α`, `-1 < β`), the argument `α + β + 1 = 0` hits the simple pole of `Γ` (an
indeterminate `0 · ∞` form whose analytic limit is `Γ(1) = 1`), whereas the actual squared
norm is `d.H 0 = π` (captured unconditionally by `jacobi_normSq_zero_beta`). -/
theorem erratum_1338_jacobi_gamma_zero_sum :
    let α : ℝ := -(1 / 2 : ℝ)
    let β : ℝ := -(1 / 2 : ℝ)
    let w := jacobiPearsonWeight α β (by norm_num) (by norm_num)
    let d := canonicalGaussBorel w.bilinearForm (jacobiPearsonWeight_isQuasiDefinite α β _ _)
    (-1 < α ∧ -1 < β) ∧
      α + β + 1 = 0 ∧
      d.H 0 = Real.pi := by
  intro α β w d
  have hH0_eq : w.bilinearForm 1 1 = d.H 0 := by
    have h1 := orthogonality_poly₁_monomial d (k := 0) (l := 0) le_rfl
    rw [poly₁_zero, pow_zero] at h1
    simpa only [↓reduceIte] using h1
  have hH0 : d.H 0 = Real.pi := by
    rw [← hH0_eq]
    dsimp only [w]
    rw [jacobiPearsonWeight_H_zero_beta α β (by norm_num) (by norm_num), ProbabilityTheory.beta]
    have hsum : α + β + 1 = 0 := by dsimp [α, β]; ring
    have ha1 : α + 1 = (1 / 2 : ℝ) := by dsimp [α]; ring
    rw [hsum, ha1, Real.rpow_zero, one_mul, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
      Real.Gamma_one, div_one, Real.Gamma_one_half_eq, Real.mul_self_sqrt Real.pi_pos.le]
  exact ⟨⟨by norm_num, by norm_num⟩, by dsimp [α, β]; ring, hH0⟩

/-- `paper.tex:1409` writes `\langle P(x), Q(y) W_G(y) \rangle_{\hat u} =
\langle P(x) W_C(x), Q(y) \rangle_u` for pure Christoffel transformations (`\hat u = W_C u`):
on the Legendre weight with `W_C = 1`, `W_G = X`, `P = Q = 1`, the LHS vanishes while the RHS
equals `2`. -/
theorem erratum_1409_christoffel_spurious_W_G :
    let w := jacobiPearsonWeight 0 0 (by norm_num) (by norm_num)
    let W_C : ℝ[X] := 1
    let W_G : ℝ[X] := X
    christoffelBilinearForm W_C w.bilinearForm 1 (1 * W_G) = 0 ∧
      w.bilinearForm (1 * W_C) 1 = 2 ∧
      christoffelBilinearForm W_C w.bilinearForm 1 (1 * W_G) ≠ w.bilinearForm (1 * W_C) 1 := by
  intro w W_C W_G
  have hlhs : christoffelBilinearForm W_C w.bilinearForm 1 (1 * W_G) = 0 := by
    rw [christoffelBilinearForm_apply, one_mul, one_mul]
    change w.bilinearForm 1 X = 0
    rw [w.bilinearForm_symm 1 X, legendre_integral_Ioo]
    simp [integral_id]
  have hrhs : w.bilinearForm (1 * W_C) 1 = 2 := by
    rw [one_mul]
    change w.bilinearForm 1 1 = 2
    rw [legendre_integral_Ioo]
    simp [intervalIntegral.integral_const]; norm_num
  refine ⟨hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]; norm_num

end Papers.arxiv_1907_04280


module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Erdélyi, "Arestov's theorems on
   Bernstein's inequality", arXiv:1904.11887v1, https://arxiv.org/abs/1904.11887. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.MeasureTheory.Integral.CircleAverage
public import Papers.arxiv_1904_11887.Basic

/-!
# Circle Means, Mahler Measure, and Associated-Polynomial Bridges for Trigonometric Polynomials

This module develops the unit-circle Mahler measure, $L^p$ means, and $L^\infty$ supremum norm for
complex Laurent (trigonometric) polynomials, and bridges them to `Polynomial.mahlerMeasure`,
`polyCircleLpNorm`, and `polyCircleSupNorm` via `associatedPoly` and
`Polynomial.toLaurent`, following Section 1 of Tamás Erdélyi, *Arestov's theorems on Bernstein's
inequality* (`arXiv:1904.11887v1`).

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1904_11887.trigLogMahlerMeasure`: logarithmic Mahler measure
  $\frac{1}{2\pi}\int_0^{2\pi} \log |f(e^{it})|\,dt$ of a complex Laurent polynomial.
- `Papers.arxiv_1904_11887.trigMahlerMeasure`: exponential Mahler measure $\|f\|_0 = M_0(f)$.
- `Papers.arxiv_1904_11887.trigCircleLpNorm`, `Papers.arxiv_1904_11887.polyCircleLpNorm`:
  unit-circle $L^p$ mean $\|f\|_p = M_p(f)$ for $p > 0$.
- `Papers.arxiv_1904_11887.trigCircleSupNorm`, `Papers.arxiv_1904_11887.polyCircleSupNorm`:
  unit-circle supremum norm $\|f\|_\infty$.
- `Papers.arxiv_1904_11887.trigLogMahlerMeasure_eq_logMahlerMeasure_associatedPoly`,
  `Papers.arxiv_1904_11887.trigMahlerMeasure_eq_mahlerMeasure_associatedPoly`,
  `Papers.arxiv_1904_11887.trigCircleLpNorm_eq_circleLpNorm_associatedPoly`,
  `Papers.arxiv_1904_11887.trigCircleSupNorm_eq_circleSupNorm_associatedPoly`: unit-circle norm
  bridges via `associatedPoly`.
- `Papers.arxiv_1904_11887.trigMahlerMeasure_toLaurent`,
  `Papers.arxiv_1904_11887.trigCircleLpNorm_toLaurent`,
  `Papers.arxiv_1904_11887.trigCircleSupNorm_toLaurent`: algebraic-to-trigonometric norm
  preservation under `Polynomial.toLaurent`.
- `Papers.arxiv_1904_11887.trigMahlerMeasure_mul`,
  `Papers.arxiv_1904_11887.trigMahlerMeasure_invert`,
  `Papers.arxiv_1904_11887.trigMahlerMeasure_eq_leadingCoeff_mul_prod_roots`,
  `Papers.arxiv_1904_11887.trigMahlerMeasure_mono_of_norm_le_on_sphere`: multiplicativity,
  inversion invariance, Jensen's product formula, and sphere monotonicity of `trigMahlerMeasure`.

## Source correspondence

Corresponds to Section 1 of `main.tex` (`lines 54–68`):
- Mahler measure $\|Q\|_0 = M_0(Q)$ (`lines 55–57`):
  `Papers.arxiv_1904_11887.trigLogMahlerMeasure`,
  `Papers.arxiv_1904_11887.trigMahlerMeasure`
- Unit-circle $L^p$ mean $\|Q\|_p = M_p(Q)$ (`lines 60–61`):
  `Papers.arxiv_1904_11887.trigCircleLpNorm`,
  `Papers.arxiv_1904_11887.polyCircleLpNorm`
- Unit-circle supremum norm $\|Q\|_\infty = M_\infty(Q) = \max_{t \in [0, 2\pi]} |Q(e^{it})|$
  (`lines 62–63`):
  `Papers.arxiv_1904_11887.trigCircleSupNorm`,
  `Papers.arxiv_1904_11887.polyCircleSupNorm`,
  `Papers.arxiv_1904_11887.isGreatest_trigCircleSupNorm`
- Jensen factorization formula $M_0(Q) = |c| \prod_{k=1}^n \max\{1, |z_k|\}$ (`lines 64–67`):
  `Papers.arxiv_1904_11887.trigMahlerMeasure_eq_leadingCoeff_mul_prod_roots`
-/

public section

namespace Papers.arxiv_1904_11887

open LaurentPolynomial MeasureTheory Metric Set Real
open scoped Polynomial LaurentPolynomial Real Interval

/-! ### Circle Mahler measure, $L^p$ means, and supremum norm -/

/-- The logarithmic Mahler measure $\frac{1}{2\pi}\int_0^{2\pi} \log |f(e^{it})|\,dt$ of a
complex Laurent polynomial on the unit circle. -/
noncomputable def trigLogMahlerMeasure (f : LaurentPolynomial ℂ) : ℝ :=
  Real.circleAverage (fun z ↦ Real.log ‖evalComplex f z‖) 0 1

/-- Definitional unfolding of `trigLogMahlerMeasure`. -/
theorem trigLogMahlerMeasure_def (f : LaurentPolynomial ℂ) :
    trigLogMahlerMeasure f = Real.circleAverage (fun z ↦ Real.log ‖evalComplex f z‖) 0 1 := by
  rfl

/-- The logarithmic Mahler measure of `0` is `0`. -/
@[simp, grind =]
theorem trigLogMahlerMeasure_zero :
    trigLogMahlerMeasure (0 : LaurentPolynomial ℂ) = 0 := by
  simp [trigLogMahlerMeasure_def, Real.circleAverage_const]

/-- Negation preserves `trigLogMahlerMeasure`. -/
@[simp, grind =]
theorem trigLogMahlerMeasure_neg (f : LaurentPolynomial ℂ) :
    trigLogMahlerMeasure (-f) = trigLogMahlerMeasure f := by
  simp [trigLogMahlerMeasure_def]

/-- The logarithmic Mahler measure of a constant Laurent polynomial `C c` is `log ‖c‖`. -/
@[simp, grind =]
theorem trigLogMahlerMeasure_C (c : ℂ) :
    trigLogMahlerMeasure (C c) = Real.log ‖c‖ := by
  rw [trigLogMahlerMeasure_def, Real.circleAverage_const_on_circle (a := Real.log ‖c‖)]
  intro z hz
  have hz0 : z ≠ 0 := by
    rw [abs_one, mem_sphere_zero_iff_norm] at hz
    exact norm_ne_zero_iff.mp (hz.symm ▸ one_ne_zero)
  rw [evalComplex_C hz0]

/-- The logarithmic Mahler measure of `1` is `0`. -/
@[simp, grind =]
theorem trigLogMahlerMeasure_one :
    trigLogMahlerMeasure (1 : LaurentPolynomial ℂ) = 0 := by
  rw [← map_one C, trigLogMahlerMeasure_C, norm_one, Real.log_one]

/-- Every Laurent monomial `T j` has logarithmic Mahler measure `0`. -/
@[simp, grind =]
theorem trigLogMahlerMeasure_T (j : ℤ) :
    trigLogMahlerMeasure (T j : LaurentPolynomial ℂ) = 0 := by
  rw [trigLogMahlerMeasure_def, Real.circleAverage_const_on_circle (a := 0)]
  intro z hz
  rw [abs_one, mem_sphere_zero_iff_norm] at hz
  simp [hz]

/-- The Mahler measure $M_0(f) = \|f\|_0$ of a complex Laurent polynomial on the unit circle,
defined as $\exp(\mathrm{trigLogMahlerMeasure}\,f)$ for $f \neq 0$ and `0` for $f = 0$. -/
noncomputable def trigMahlerMeasure (f : LaurentPolynomial ℂ) : ℝ :=
  if f ≠ 0 then Real.exp (trigLogMahlerMeasure f) else 0

/-- Definitional unfolding of `trigMahlerMeasure`. -/
theorem trigMahlerMeasure_def (f : LaurentPolynomial ℂ) :
    trigMahlerMeasure f = if f ≠ 0 then Real.exp (trigLogMahlerMeasure f) else 0 := by
  rfl

/-- The Mahler measure of `0` is `0`. -/
@[simp, grind =]
theorem trigMahlerMeasure_zero :
    trigMahlerMeasure (0 : LaurentPolynomial ℂ) = 0 := by
  simp [trigMahlerMeasure_def]

/-- For $f \neq 0$, `trigMahlerMeasure f` equals `Real.exp (trigLogMahlerMeasure f)`. -/
theorem trigMahlerMeasure_def_of_ne_zero {f : LaurentPolynomial ℂ} (hf : f ≠ 0) :
    trigMahlerMeasure f = Real.exp (trigLogMahlerMeasure f) := by
  simp [trigMahlerMeasure_def, hf]

/-- The logarithmic Mahler measure is the real logarithm of `trigMahlerMeasure` for all
$f \in \mathbb{C}[T;T^{-1}]$. -/
theorem trigLogMahlerMeasure_eq_log_trigMahlerMeasure (f : LaurentPolynomial ℂ) :
    trigLogMahlerMeasure f = Real.log (trigMahlerMeasure f) := by
  by_cases hf : f = 0
  · subst hf; simp
  · rw [trigMahlerMeasure_def_of_ne_zero hf, Real.log_exp]

/-- The Mahler measure `trigMahlerMeasure f` is always nonnegative. -/
theorem trigMahlerMeasure_nonneg (f : LaurentPolynomial ℂ) :
    0 ≤ trigMahlerMeasure f := by
  by_cases hf : f = 0
  · subst hf; simp
  · rw [trigMahlerMeasure_def_of_ne_zero hf]; exact (Real.exp_pos _).le

/-- The Mahler measure of a nonzero Laurent polynomial is strictly positive. -/
theorem trigMahlerMeasure_pos_of_ne_zero {f : LaurentPolynomial ℂ} (hf : f ≠ 0) :
    0 < trigMahlerMeasure f := by
  rw [trigMahlerMeasure_def_of_ne_zero hf]; exact Real.exp_pos _

/-- A complex Laurent polynomial has zero Mahler measure iff it is identically `0`. -/
@[simp, grind =]
theorem trigMahlerMeasure_eq_zero_iff {f : LaurentPolynomial ℂ} :
    trigMahlerMeasure f = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ trigMahlerMeasure_zero⟩
  by_contra hf
  exact (trigMahlerMeasure_pos_of_ne_zero hf).ne' h

/-- Negation preserves `trigMahlerMeasure`. -/
@[simp, grind =]
theorem trigMahlerMeasure_neg (f : LaurentPolynomial ℂ) :
    trigMahlerMeasure (-f) = trigMahlerMeasure f := by
  by_cases hf : f = 0
  · subst hf; simp
  · rw [trigMahlerMeasure_def_of_ne_zero (neg_ne_zero.mpr hf),
      trigMahlerMeasure_def_of_ne_zero hf, trigLogMahlerMeasure_neg]

/-- The Mahler measure of a constant Laurent polynomial `C c` equals `‖c‖`. -/
@[simp, grind =]
theorem trigMahlerMeasure_C (c : ℂ) :
    trigMahlerMeasure (C c) = ‖c‖ := by
  by_cases hc : c = 0
  · subst hc; simp
  · have hCc : (C c : LaurentPolynomial ℂ) ≠ 0 := by simpa using hc
    rw [trigMahlerMeasure_def_of_ne_zero hCc, trigLogMahlerMeasure_C,
      Real.exp_log (norm_pos_iff.mpr hc)]

/-- The Mahler measure of `1` is `1`. -/
@[simp, grind =]
theorem trigMahlerMeasure_one :
    trigMahlerMeasure (1 : LaurentPolynomial ℂ) = 1 := by
  rw [← map_one C, trigMahlerMeasure_C, norm_one]

/-- Every Laurent monomial `T j` has Mahler measure `1`. -/
@[simp, grind =]
theorem trigMahlerMeasure_T (j : ℤ) :
    trigMahlerMeasure (T j : LaurentPolynomial ℂ) = 1 := by
  have hTj : (T j : LaurentPolynomial ℂ) ≠ 0 :=
    fun h ↦ (one_ne_zero (α := ℂ)) (by simpa using congrArg (evalComplex · (1 : ℂ)) h)
  rw [trigMahlerMeasure_def_of_ne_zero hTj, trigLogMahlerMeasure_T, Real.exp_zero]

/-- The unit-circle $L^p$ mean
$\|f\|_p = \bigl(\frac{1}{2\pi}\int_0^{2\pi} |f(e^{it})|^p\,dt\bigr)^{1/p}$
of a complex Laurent polynomial. -/
noncomputable def trigCircleLpNorm (p : ℝ) (f : LaurentPolynomial ℂ) : ℝ :=
  (Real.circleAverage (fun z ↦ ‖evalComplex f z‖ ^ p) 0 1) ^ p⁻¹

/-- Definitional unfolding of `trigCircleLpNorm`. -/
theorem trigCircleLpNorm_def (p : ℝ) (f : LaurentPolynomial ℂ) :
    trigCircleLpNorm p f = (Real.circleAverage (fun z ↦ ‖evalComplex f z‖ ^ p) 0 1) ^ p⁻¹ := by
  rfl

private lemma circleAverage_norm_evalComplex_rpow_nonneg (p : ℝ) (f : LaurentPolynomial ℂ) :
    0 ≤ Real.circleAverage (fun z ↦ ‖evalComplex f z‖ ^ p) 0 1 :=
  Real.circleAverage_nonneg_of_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _

/-- The unit-circle $L^p$ mean `trigCircleLpNorm p f` is always nonnegative. -/
theorem trigCircleLpNorm_nonneg (p : ℝ) (f : LaurentPolynomial ℂ) :
    0 ≤ trigCircleLpNorm p f :=
  Real.rpow_nonneg (circleAverage_norm_evalComplex_rpow_nonneg p f) _

/-- For $0 < p$, raising `trigCircleLpNorm p f` to the $p$-th power recovers the unit-circle
average of $|f(z)|^p$. -/
theorem trigCircleLpNorm_rpow {p : ℝ} (hp : 0 < p) (f : LaurentPolynomial ℂ) :
    trigCircleLpNorm p f ^ p = Real.circleAverage (fun z ↦ ‖evalComplex f z‖ ^ p) 0 1 :=
  Real.rpow_inv_rpow (circleAverage_norm_evalComplex_rpow_nonneg p f) hp.ne'

/-- For $0 < p$, the zero Laurent polynomial has unit-circle $L^p$ mean `0`. -/
@[simp, grind =]
theorem trigCircleLpNorm_zero {p : ℝ} (hp : 0 < p) :
    trigCircleLpNorm p (0 : LaurentPolynomial ℂ) = 0 := by
  simp [trigCircleLpNorm_def, Real.zero_rpow hp.ne', Real.circleAverage_const,
    Real.zero_rpow (inv_ne_zero hp.ne')]

/-- Negation preserves `trigCircleLpNorm`. -/
@[simp, grind =]
theorem trigCircleLpNorm_neg (p : ℝ) (f : LaurentPolynomial ℂ) :
    trigCircleLpNorm p (-f) = trigCircleLpNorm p f := by
  simp [trigCircleLpNorm_def]

/-- Scalar homogeneity of `trigCircleLpNorm` for $0 < p$. -/
theorem trigCircleLpNorm_smul {p : ℝ} (hp : 0 < p) (c : ℂ) (f : LaurentPolynomial ℂ) :
    trigCircleLpNorm p (c • f) = ‖c‖ * trigCircleLpNorm p f := by
  rw [trigCircleLpNorm_def, trigCircleLpNorm_def]
  have hfun : (fun z : ℂ ↦ ‖evalComplex (c • f) z‖ ^ p) =
      fun z : ℂ ↦ (‖c‖ ^ p) • (‖evalComplex f z‖ ^ p) := by
    ext z
    rw [evalComplex_smul, norm_mul, Real.mul_rpow (norm_nonneg c) (norm_nonneg _), smul_eq_mul]
  rw [hfun, Real.circleAverage_fun_smul, smul_eq_mul,
    Real.mul_rpow (Real.rpow_nonneg (norm_nonneg c) p)
      (circleAverage_norm_evalComplex_rpow_nonneg p f),
    Real.rpow_rpow_inv (norm_nonneg c) hp.ne']

/-- Left multiplication by `C c` scales `trigCircleLpNorm` by `‖c‖` for $0 < p$. -/
@[simp, grind =]
theorem trigCircleLpNorm_C_mul {p : ℝ} (hp : 0 < p) (c : ℂ) (f : LaurentPolynomial ℂ) :
    trigCircleLpNorm p (C c * f) = ‖c‖ * trigCircleLpNorm p f := by
  rw [← smul_eq_C_mul, trigCircleLpNorm_smul hp]

/-- The unit-circle supremum norm $\|f\|_\infty = \sup_{|z|=1} |f(z)|$ of a complex Laurent
polynomial. -/
noncomputable def trigCircleSupNorm (f : LaurentPolynomial ℂ) : ℝ :=
  sSup ((fun z : ℂ ↦ ‖evalComplex f z‖) '' Metric.sphere 0 1)

/-- Definitional unfolding of `trigCircleSupNorm`. -/
theorem trigCircleSupNorm_def (f : LaurentPolynomial ℂ) :
    trigCircleSupNorm f = sSup ((fun z : ℂ ↦ ‖evalComplex f z‖) '' Metric.sphere 0 1) := by
  rfl

private lemma sphere_zero_one_nonempty : (Metric.sphere (0 : ℂ) 1).Nonempty := ⟨1, by simp⟩

/-- On the compact unit circle, `‖evalComplex f z‖` attains `trigCircleSupNorm f` as a greatest
element. -/
theorem isGreatest_trigCircleSupNorm (f : LaurentPolynomial ℂ) :
    IsGreatest ((fun z : ℂ ↦ ‖evalComplex f z‖) '' Metric.sphere 0 1) (trigCircleSupNorm f) := by
  have hcomp : IsCompact ((fun z : ℂ ↦ ‖evalComplex f z‖) '' Metric.sphere 0 1) :=
    (isCompact_sphere (0 : ℂ) 1).image_of_continuousOn (continuousOn_evalComplex_sphere f).norm
  exact ⟨hcomp.sSup_mem (sphere_zero_one_nonempty.image _), fun _ hy ↦ le_csSup hcomp.bddAbove hy⟩

/-- Pointwise upper bound on `Metric.sphere (0 : ℂ) 1` by `trigCircleSupNorm`. -/
theorem norm_evalComplex_le_trigCircleSupNorm {f : LaurentPolynomial ℂ} {z : ℂ}
    (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    ‖evalComplex f z‖ ≤ trigCircleSupNorm f :=
  (isGreatest_trigCircleSupNorm f).2 ⟨z, hz, rfl⟩

/-- The unit-circle supremum norm `trigCircleSupNorm f` is always nonnegative. -/
theorem trigCircleSupNorm_nonneg (f : LaurentPolynomial ℂ) :
    0 ≤ trigCircleSupNorm f :=
  (norm_nonneg _).trans (norm_evalComplex_le_trigCircleSupNorm (z := 1) (by simp))

/-- Upper-bound characterization of `trigCircleSupNorm`. -/
theorem trigCircleSupNorm_le_iff {f : LaurentPolynomial ℂ} {M : ℝ} :
    trigCircleSupNorm f ≤ M ↔ ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖evalComplex f z‖ ≤ M := by
  refine ⟨fun h z hz ↦ (norm_evalComplex_le_trigCircleSupNorm hz).trans h, fun h ↦ ?_⟩
  refine csSup_le (sphere_zero_one_nonempty.image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact h z hz

/-- The unit-circle supremum norm of `0` is `0`. -/
@[simp, grind =]
theorem trigCircleSupNorm_zero :
    trigCircleSupNorm (0 : LaurentPolynomial ℂ) = 0 := by
  refine le_antisymm (trigCircleSupNorm_le_iff.mpr fun z _ ↦ by simp)
    (trigCircleSupNorm_nonneg 0)

/-- Negation preserves `trigCircleSupNorm`. -/
@[simp, grind =]
theorem trigCircleSupNorm_neg (f : LaurentPolynomial ℂ) :
    trigCircleSupNorm (-f) = trigCircleSupNorm f := by
  simp [trigCircleSupNorm_def]

/-- A complex Laurent polynomial has zero `trigCircleSupNorm` iff it is identically `0`. -/
@[simp, grind =]
theorem trigCircleSupNorm_eq_zero_iff {f : LaurentPolynomial ℂ} :
    trigCircleSupNorm f = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ eq_zero_of_forall_mem_sphere_evalComplex_eq_zero fun z hz ↦ ?_, ?_⟩
  · exact norm_eq_zero.mp (le_antisymm
      ((norm_evalComplex_le_trigCircleSupNorm hz).trans_eq h) (norm_nonneg _))
  · rintro rfl; exact trigCircleSupNorm_zero

/-- The unit-circle $L^p$ mean
$\|P\|_p = \bigl(\frac{1}{2\pi}\int_0^{2\pi} |P(e^{it})|^p\,dt\bigr)^{1/p}$
of a complex algebraic polynomial. -/
noncomputable def polyCircleLpNorm (p : ℝ) (P : Polynomial ℂ) : ℝ :=
  (Real.circleAverage (fun z ↦ ‖P.eval z‖ ^ p) 0 1) ^ p⁻¹

/-- Definitional unfolding of `polyCircleLpNorm`. -/
theorem polyCircleLpNorm_def (p : ℝ) (P : Polynomial ℂ) :
    polyCircleLpNorm p P = (Real.circleAverage (fun z ↦ ‖P.eval z‖ ^ p) 0 1) ^ p⁻¹ := by
  rfl

/-- The unit-circle supremum norm $\|P\|_\infty = \sup_{|z|=1} |P(z)|$ of a complex algebraic
polynomial. -/
noncomputable def polyCircleSupNorm (P : Polynomial ℂ) : ℝ :=
  sSup ((fun z : ℂ ↦ ‖P.eval z‖) '' Metric.sphere 0 1)

/-- Definitional unfolding of `polyCircleSupNorm`. -/
theorem polyCircleSupNorm_def (P : Polynomial ℂ) :
    polyCircleSupNorm P = sSup ((fun z : ℂ ↦ ‖P.eval z‖) '' Metric.sphere 0 1) := by
  rfl

/-! ### Bridges to algebraic polynomials via `associatedPoly` -/

/-- Every complex Laurent polynomial belongs to `trigPolySubmodule n` for some degree bound `n`. -/
theorem exists_mem_trigPolySubmodule (f : LaurentPolynomial ℂ) :
    ∃ n : ℕ, f ∈ trigPolySubmodule n := by
  refine ⟨f.coeff.support.sup Int.natAbs, ?_⟩
  rw [mem_trigPolySubmodule_iff]
  intro j hj
  by_contra hne
  have hle : j.natAbs ≤ f.coeff.support.sup Int.natAbs :=
    Finset.le_sup (Finsupp.mem_support_iff.mpr hne)
  have habs : |j| = (j.natAbs : ℤ) := (Int.natCast_natAbs j).symm
  omega

/-- For $f \in \mathcal{T}_n^c$, `trigCircleSupNorm f` equals
`polyCircleSupNorm (associatedPoly n f)`. -/
theorem trigCircleSupNorm_eq_circleSupNorm_associatedPoly {n : ℕ} {f : LaurentPolynomial ℂ}
    (hf : f ∈ trigPolySubmodule n) :
    trigCircleSupNorm f = polyCircleSupNorm (associatedPoly n f) := by
  rw [trigCircleSupNorm_def, polyCircleSupNorm_def]
  congr 1
  ext y
  simp only [Set.mem_image, mem_sphere_zero_iff_norm]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, norm_eval_associatedPoly_of_norm_eq_one hf hz⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, (norm_eval_associatedPoly_of_norm_eq_one hf hz).symm⟩

/-- For $f \in \mathcal{T}_n^c$, `trigLogMahlerMeasure f` equals
`(associatedPoly n f).logMahlerMeasure`. -/
theorem trigLogMahlerMeasure_eq_logMahlerMeasure_associatedPoly {n : ℕ} {f : LaurentPolynomial ℂ}
    (hf : f ∈ trigPolySubmodule n) :
    trigLogMahlerMeasure f = (associatedPoly n f).logMahlerMeasure := by
  rw [trigLogMahlerMeasure_def, Polynomial.logMahlerMeasure_def]
  refine Real.circleAverage_congr_sphere fun z hz ↦ ?_
  rw [abs_one, mem_sphere_zero_iff_norm] at hz
  rw [norm_eval_associatedPoly_of_norm_eq_one hf hz]

/-- For $f \in \mathcal{T}_n^c$, `trigMahlerMeasure f` equals
`(associatedPoly n f).mahlerMeasure`. -/
theorem trigMahlerMeasure_eq_mahlerMeasure_associatedPoly {n : ℕ} {f : LaurentPolynomial ℂ}
    (hf : f ∈ trigPolySubmodule n) :
    trigMahlerMeasure f = (associatedPoly n f).mahlerMeasure := by
  by_cases hf0 : f = 0
  · subst hf0; simp
  · have hp0 : associatedPoly n f ≠ 0 := by rwa [ne_eq, associatedPoly_eq_zero_iff hf]
    rw [trigMahlerMeasure_def_of_ne_zero hf0,
      trigLogMahlerMeasure_eq_logMahlerMeasure_associatedPoly hf,
      Polynomial.logMahlerMeasure_eq_log_MahlerMeasure,
      Real.exp_log (Polynomial.mahlerMeasure_pos_of_ne_zero hp0)]

/-- For $f \in \mathcal{T}_n^c$, `trigCircleLpNorm p f` equals
`polyCircleLpNorm p (associatedPoly n f)`. -/
theorem trigCircleLpNorm_eq_circleLpNorm_associatedPoly (p : ℝ) {n : ℕ} {f : LaurentPolynomial ℂ}
    (hf : f ∈ trigPolySubmodule n) :
    trigCircleLpNorm p f = polyCircleLpNorm p (associatedPoly n f) := by
  rw [trigCircleLpNorm_def, polyCircleLpNorm_def]
  congr 1
  refine Real.circleAverage_congr_sphere fun z hz ↦ ?_
  rw [abs_one, mem_sphere_zero_iff_norm] at hz
  rw [norm_eval_associatedPoly_of_norm_eq_one hf hz]

/-- For $f \in \mathcal{T}_n^c$, the logarithmic Mahler measure of `derivative f` equals that of
`associatedPoly n (T 1 * derivative f)`. -/
theorem trigLogMahlerMeasure_derivative_eq {n : ℕ} {f : LaurentPolynomial ℂ}
    (hf : f ∈ trigPolySubmodule n) :
    trigLogMahlerMeasure (derivative f) =
      (associatedPoly n (T 1 * derivative f)).logMahlerMeasure := by
  rw [trigLogMahlerMeasure_eq_logMahlerMeasure_associatedPoly
      (derivative_mem_trigPolySubmodule_succ hf),
    associatedPoly_succ_derivative]

/-- For $f \in \mathcal{T}_n^c$, the Mahler measure of `derivative f` equals that of
`associatedPoly n (T 1 * derivative f)`. -/
theorem trigMahlerMeasure_derivative_eq {n : ℕ} {f : LaurentPolynomial ℂ}
    (hf : f ∈ trigPolySubmodule n) :
    trigMahlerMeasure (derivative f) = (associatedPoly n (T 1 * derivative f)).mahlerMeasure := by
  rw [trigMahlerMeasure_eq_mahlerMeasure_associatedPoly (derivative_mem_trigPolySubmodule_succ hf),
    associatedPoly_succ_derivative]

/-- For every complex Laurent polynomial `f`, `z ↦ Real.log ‖evalComplex f z‖` is circle
integrable on the unit circle. -/
theorem circleIntegrable_log_norm_evalComplex (f : LaurentPolynomial ℂ) :
    CircleIntegrable (fun z ↦ Real.log ‖evalComplex f z‖) 0 1 := by
  obtain ⟨n, hf⟩ := exists_mem_trigPolySubmodule f
  refine (circleIntegrable_congr fun z hz ↦ ?_).mpr
    ((circleIntegrable_def (fun w ↦ Real.log ‖(associatedPoly n f).eval w‖) 0 1).mpr
      (associatedPoly n f).intervalIntegrable_mahlerMeasure)
  rw [abs_one, mem_sphere_zero_iff_norm] at hz
  rw [norm_eval_associatedPoly_of_norm_eq_one hf hz]

private lemma associatedPoly_mul {m n : ℕ} {f g : LaurentPolynomial ℂ}
    (hf : f ∈ trigPolySubmodule m) (hg : g ∈ trigPolySubmodule n) :
    associatedPoly (m + n) (f * g) = associatedPoly m f * associatedPoly n g := by
  apply Polynomial.toLaurent_injective
  rw [toLaurent_associatedPoly (mul_mem_trigPolySubmodule hf hg), map_mul,
    toLaurent_associatedPoly hf, toLaurent_associatedPoly hg, Nat.cast_add, T_add]
  ring

/-- Multiplicativity of the trigonometric Mahler measure. -/
theorem trigMahlerMeasure_mul (f g : LaurentPolynomial ℂ) :
    trigMahlerMeasure (f * g) = trigMahlerMeasure f * trigMahlerMeasure g := by
  obtain ⟨m, hf⟩ := exists_mem_trigPolySubmodule f
  obtain ⟨n, hg⟩ := exists_mem_trigPolySubmodule g
  rw [trigMahlerMeasure_eq_mahlerMeasure_associatedPoly (mul_mem_trigPolySubmodule hf hg),
    trigMahlerMeasure_eq_mahlerMeasure_associatedPoly hf,
    trigMahlerMeasure_eq_mahlerMeasure_associatedPoly hg,
    associatedPoly_mul hf hg, Polynomial.mahlerMeasure_mul]

/-- Left multiplication by `C c` scales `trigMahlerMeasure` by `‖c‖`. -/
@[simp, grind =]
theorem trigMahlerMeasure_C_mul (c : ℂ) (f : LaurentPolynomial ℂ) :
    trigMahlerMeasure (C c * f) = ‖c‖ * trigMahlerMeasure f := by
  rw [trigMahlerMeasure_mul, trigMahlerMeasure_C]

/-- Scalar homogeneity of `trigMahlerMeasure`. -/
theorem trigMahlerMeasure_smul (c : ℂ) (f : LaurentPolynomial ℂ) :
    trigMahlerMeasure (c • f) = ‖c‖ * trigMahlerMeasure f := by
  rw [smul_eq_C_mul, trigMahlerMeasure_C_mul]

/-- Inversion $T \mapsto T^{-1}$ preserves the logarithmic Mahler measure. -/
@[simp, grind =]
theorem trigLogMahlerMeasure_invert (f : LaurentPolynomial ℂ) :
    trigLogMahlerMeasure (LaurentPolynomial.invert f) = trigLogMahlerMeasure f := by
  rw [trigLogMahlerMeasure_def, trigLogMahlerMeasure_def, ← Real.circleAverage_zero_one_congr_inv]
  refine Real.circleAverage_congr_sphere fun z _ ↦ ?_
  rw [evalComplex_invert, inv_inv]

/-- Inversion $T \mapsto T^{-1}$ preserves the trigonometric Mahler measure. -/
@[simp, grind =]
theorem trigMahlerMeasure_invert (f : LaurentPolynomial ℂ) :
    trigMahlerMeasure (LaurentPolynomial.invert f) = trigMahlerMeasure f := by
  by_cases hf : f = 0
  · subst hf; simp
  · have hinv : LaurentPolynomial.invert f ≠ 0 := by
      simpa using (map_ne_zero_iff _ (LaurentPolynomial.invert).injective).mpr hf
    rw [trigMahlerMeasure_def_of_ne_zero hinv, trigMahlerMeasure_def_of_ne_zero hf,
      trigLogMahlerMeasure_invert]

/-- Inversion $T \mapsto T^{-1}$ preserves the trigonometric Mahler measure of `derivative f`. -/
theorem trigMahlerMeasure_derivative_invert (f : LaurentPolynomial ℂ) :
    trigMahlerMeasure (derivative (LaurentPolynomial.invert f)) =
      trigMahlerMeasure (derivative f) := by
  rw [derivative_invert, trigMahlerMeasure_neg, trigMahlerMeasure_mul, trigMahlerMeasure_T,
    one_mul, trigMahlerMeasure_invert]

/-- Jensen's factorization formula for the trigonometric Mahler measure of $f \in \mathcal{T}_n^c$
with $f_n \neq 0$: $M_0(f) = |f_n| \prod_{\zeta} \max\{1, |\zeta|\}$, where $\zeta$ runs over the
roots of `associatedPoly n f` counted with multiplicity. -/
theorem trigMahlerMeasure_eq_leadingCoeff_mul_prod_roots {n : ℕ} {f : LaurentPolynomial ℂ}
    (hf : f ∈ trigPolySubmodule n) (hn : f.coeff (n : ℤ) ≠ 0) :
    trigMahlerMeasure f =
      ‖f.coeff (n : ℤ)‖ * ((associatedPoly n f).roots.map (fun a ↦ max 1 ‖a‖)).prod := by
  rw [trigMahlerMeasure_eq_mahlerMeasure_associatedPoly hf,
    Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots,
    leadingCoeff_associatedPoly_of_coeff_ne_zero hf hn]

/-- Monotonicity of `trigMahlerMeasure` under pointwise norm domination on the unit circle. -/
theorem trigMahlerMeasure_mono_of_norm_le_on_sphere {f g : LaurentPolynomial ℂ}
    (h : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖evalComplex f z‖ ≤ ‖evalComplex g z‖) :
    trigMahlerMeasure f ≤ trigMahlerMeasure g := by
  by_cases hf : f = 0
  · subst hf; rw [trigMahlerMeasure_zero]; exact trigMahlerMeasure_nonneg g
  have hg : g ≠ 0 := by
    intro hg0
    apply hf
    refine eq_zero_of_forall_mem_sphere_evalComplex_eq_zero fun z hz ↦ ?_
    have hle := h z hz
    rw [hg0, evalComplex_zero, norm_zero] at hle
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  rw [trigMahlerMeasure_def_of_ne_zero hf, trigMahlerMeasure_def_of_ne_zero hg, Real.exp_le_exp]
  rw [trigLogMahlerMeasure_def, trigLogMahlerMeasure_def, Real.circleAverage_def,
    Real.circleAverage_def, smul_eq_mul, smul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr Real.two_pi_pos.le)
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
    intervalIntegral.integral_of_le Real.two_pi_pos.le]
  have hintf : IntegrableOn (fun θ ↦ Real.log ‖evalComplex f (circleMap 0 1 θ)‖) (Ioc 0 (2 * π)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp
      ((circleIntegrable_def _ 0 1).mp (circleIntegrable_log_norm_evalComplex f))
  have hintg : IntegrableOn (fun θ ↦ Real.log ‖evalComplex g (circleMap 0 1 θ)‖) (Ioc 0 (2 * π)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp
      ((circleIntegrable_def _ 0 1).mp (circleIntegrable_log_norm_evalComplex g))
  refine MeasureTheory.integral_mono_ae hintf hintg ?_
  obtain ⟨n, hfn⟩ := exists_mem_trigPolySubmodule f
  have hp0 : associatedPoly n f ≠ 0 := (associatedPoly_eq_zero_iff hfn).not.mpr hf
  let S : Set ℝ := {θ ∈ Ioc 0 (2 * π) | evalComplex f (circleMap 0 1 θ) = 0}
  have hS_fin : S.Finite := by
    refine Set.Finite.of_finite_image (f := circleMap 0 1) ?_ ?_
    · refine (associatedPoly n f).roots.finite_toSet.subset ?_
      rintro z ⟨θ, ⟨_, hθz⟩, rfl⟩
      have hz0 : circleMap 0 1 θ ≠ 0 := by
        simp
      change circleMap 0 1 θ ∈ (associatedPoly n f).roots
      rw [Polynomial.mem_roots hp0, Polynomial.IsRoot, eval_associatedPoly_eq_zero_iff hfn hz0]
      exact hθz
    · have hinj : (Ι (0 : ℝ) (2 * π)).InjOn (circleMap 0 1) :=
        injOn_circleMap_of_abs_sub_le one_ne_zero
          (by rw [zero_sub, abs_neg, abs_of_nonneg Real.two_pi_pos.le])
      rw [Set.uIoc_of_le Real.two_pi_pos.le] at hinj
      exact hinj.mono fun θ hθ ↦ hθ.1
  have hS_ae : ∀ᵐ θ ∂volume, θ ∉ S :=
    ae_iff.mpr (by simpa [S, and_assoc] using hS_fin.measure_zero volume)
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hS_ae] with θ hθIoc hθnS
  have hfz : evalComplex f (circleMap 0 1 θ) ≠ 0 := fun h0 ↦ hθnS ⟨hθIoc, h0⟩
  have hmem : circleMap 0 1 θ ∈ Metric.sphere (0 : ℂ) 1 :=
    circleMap_mem_sphere (0 : ℂ) one_pos.le θ
  exact Real.log_le_log (norm_pos_iff.mpr hfz) (h _ hmem)

/-! ### Bridges for algebraic polynomials under `Polynomial.toLaurent` -/

/-- Embedding a complex algebraic polynomial via `Polynomial.toLaurent` preserves its logarithmic
Mahler measure. -/
@[simp, grind =]
theorem trigLogMahlerMeasure_toLaurent (P : Polynomial ℂ) :
    trigLogMahlerMeasure P.toLaurent = P.logMahlerMeasure := by
  rw [trigLogMahlerMeasure_def, Polynomial.logMahlerMeasure_def]
  refine Real.circleAverage_congr_sphere fun z hz ↦ ?_
  rw [abs_one, mem_sphere_zero_iff_norm] at hz
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (hz.symm ▸ one_ne_zero)
  rw [evalComplex_toLaurent hz0]

/-- Embedding a complex algebraic polynomial via `Polynomial.toLaurent` preserves its Mahler
measure. -/
@[simp, grind =]
theorem trigMahlerMeasure_toLaurent (P : Polynomial ℂ) :
    trigMahlerMeasure P.toLaurent = P.mahlerMeasure := by
  by_cases hP : P = 0
  · subst hP; simp
  · have hL : P.toLaurent ≠ 0 :=
      (map_ne_zero_iff _ Polynomial.toLaurent_injective).mpr hP
    rw [trigMahlerMeasure_def_of_ne_zero hL, trigLogMahlerMeasure_toLaurent,
      Polynomial.logMahlerMeasure_eq_log_MahlerMeasure,
      Real.exp_log (Polynomial.mahlerMeasure_pos_of_ne_zero hP)]

/-- Embedding a complex algebraic polynomial via `Polynomial.toLaurent` preserves its unit-circle
$L^p$ mean. -/
@[simp, grind =]
theorem trigCircleLpNorm_toLaurent (p : ℝ) (P : Polynomial ℂ) :
    trigCircleLpNorm p P.toLaurent = polyCircleLpNorm p P := by
  rw [trigCircleLpNorm_def, polyCircleLpNorm_def]
  congr 1
  refine Real.circleAverage_congr_sphere fun z hz ↦ ?_
  rw [abs_one, mem_sphere_zero_iff_norm] at hz
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (hz.symm ▸ one_ne_zero)
  rw [evalComplex_toLaurent hz0]

/-- Embedding a complex algebraic polynomial via `Polynomial.toLaurent` preserves its unit-circle
supremum norm. -/
@[simp, grind =]
theorem trigCircleSupNorm_toLaurent (P : Polynomial ℂ) :
    trigCircleSupNorm P.toLaurent = polyCircleSupNorm P := by
  rw [trigCircleSupNorm_def, polyCircleSupNorm_def]
  congr 1
  ext y
  simp only [Set.mem_image, mem_sphere_zero_iff_norm]
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (hz.symm ▸ one_ne_zero)
    exact ⟨z, hz, by rw [evalComplex_toLaurent hz0]⟩
  · rintro ⟨z, hz, rfl⟩
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (hz.symm ▸ one_ne_zero)
    exact ⟨z, hz, by rw [evalComplex_toLaurent hz0]⟩

/-- For $0 < p$, the unit-circle $L^p$ mean of a complex Laurent polynomial is bounded above by
its unit-circle supremum norm. -/
theorem trigCircleLpNorm_le_trigCircleSupNorm {p : ℝ} (hp : 0 < p) (f : LaurentPolynomial ℂ) :
    trigCircleLpNorm p f ≤ trigCircleSupNorm f := by
  rw [trigCircleLpNorm_def]
  have hcont : Continuous fun θ : ℝ ↦ ‖evalComplex f (circleMap 0 1 θ)‖ ^ p :=
    ((continuousOn_evalComplex_sphere f).norm.comp_continuous (continuous_circleMap 0 1) fun θ ↦
      circleMap_mem_sphere 0 one_pos.le θ).rpow_const fun _ ↦ Or.inr hp.le
  have hint : CircleIntegrable (fun z ↦ ‖evalComplex f z‖ ^ p) 0 1 := by
    rw [CircleIntegrable]
    exact hcont.intervalIntegrable 0 (2 * π)
  have havg : Real.circleAverage (fun z ↦ ‖evalComplex f z‖ ^ p) 0 1 ≤
      trigCircleSupNorm f ^ p :=
    Real.circleAverage_mono_on_of_le_circle hint fun z hz ↦
      Real.rpow_le_rpow (norm_nonneg _)
        (norm_evalComplex_le_trigCircleSupNorm (by simpa using hz)) hp.le
  calc
    (Real.circleAverage (fun z ↦ ‖evalComplex f z‖ ^ p) 0 1) ^ p⁻¹
      ≤ (trigCircleSupNorm f ^ p) ^ p⁻¹ :=
        Real.rpow_le_rpow (circleAverage_norm_evalComplex_rpow_nonneg p f) havg
          (inv_nonneg.mpr hp.le)
    _ = trigCircleSupNorm f := Real.rpow_rpow_inv (trigCircleSupNorm_nonneg f) hp.ne'

end Papers.arxiv_1904_11887

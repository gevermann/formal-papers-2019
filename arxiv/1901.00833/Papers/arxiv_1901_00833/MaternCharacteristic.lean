module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcos Matabuena, "Energy distance and
   kernel mean embedding for two sample survival test", arXiv:1901.00833 (v1),
   https://arxiv.org/abs/1901.00833v1. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.MaternSobolev
public import Papers.arxiv_1901_00833.UncensoredConsistency

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Positivity

/-!
# Matérn Characteristic Kernel, Spectral MMD Identity, and Uncensored Strong Consistency

Formalization of the Matérn benchmark kernel (Table 2, Row 4) and its strong two-sample
consistency (Equation (18)) in Section 4 of Marcos Matabuena, *"Energy distance and kernel mean
embedding for two sample survival test"*, `arXiv:1901.00833v1`, proved in Lean under standard
Lean axioms on top of the canonical Matérn correlation and spectral-density carriers in
`PaperLib.Analysis.Fourier.MaternKernel` and `PaperLib.Analysis.Fourier.MaternSobolev`.

## Main declarations

- `paperMaternKernel`, `realPaperMaternKernel`: Euclidean and 1D Matérn kernels with smoothness
  `ν` and length-scale `σ`, normalized to `1` on the diagonal `x = y` and equal off the diagonal
  to $\frac{2^{1-\nu}}{\Gamma(\nu)}\bigl(\frac{\sqrt{2\nu}\|x - y\|}{\sigma}\bigr)^\nu
  K_\nu\bigl(\frac{\sqrt{2\nu}\|x - y\|}{\sigma}\bigr)$ (`paperMaternKernel_of_ne`,
  `realPaperMaternKernel_of_ne`).
- `mmdSq_paperMaternKernel_eq_integral_maternSpectralDensity`: Bochner spectral representation of
  `mmdSq (paperMaternKernel ν σ) P Q` against `Real.maternSpectralDensity`.
- `posSemidef_paperMaternKernel`, `isCharacteristicKernel_paperMaternKernel`,
  `posSemidef_realPaperMaternKernel`, `isCharacteristicKernel_realPaperMaternKernel`: positive
  semidefiniteness and the characteristic-kernel property for `0 < ν` and `0 < σ`.
- `tendsto_ae_uncensoredMmdVStat_paperMaternKernel`,
  `tendsto_ae_uncensoredMmdUStat_paperMaternKernel`,
  `tendsto_ae_uncensoredMmdVStat_realPaperMaternKernel`,
  `tendsto_ae_uncensoredMmdUStat_realPaperMaternKernel`: almost-sure strong consistency along
  `atTop ×ˢ atTop` of the uncensored sample MMD $V$- and $U$-statistics.
- `literalTable2MaternOffDiag`, `literalTable2MaternOffDiag_one_eq_paperMaternKernel`,
  `literalTable2MaternOffDiag_eq_rpow_mul_paperMaternKernel`,
  `literalTable2MaternOffDiag_one_half_ne_paperMaternKernel`: discrepancy analysis for the
  literal off-diagonal print in Table 2, Row 4 (`document.tex`, line 808), which omits the
  exponent $\nu$ on the prefactor $\bigl(\frac{\sqrt{2\nu}\|x - y\|}{\sigma}\bigr)^\nu$.

## Source correspondence

From `document.tex` (`arXiv:1901.00833v1`, Section 4):
- Table 2, Row 4 characteristic Matérn kernel (lines 794--812): `paperMaternKernel`,
  `realPaperMaternKernel`, `paperMaternKernel_of_ne`, `isCharacteristicKernel_paperMaternKernel`,
  `isCharacteristicKernel_realPaperMaternKernel`.
- Equation (18) strong consistency of uncensored sample MMD statistics (lines 828--830):
  `tendsto_ae_uncensoredMmdVStat_paperMaternKernel`,
  `tendsto_ae_uncensoredMmdUStat_paperMaternKernel`,
  `tendsto_ae_uncensoredMmdVStat_realPaperMaternKernel`,
  `tendsto_ae_uncensoredMmdUStat_realPaperMaternKernel`.

## Formalization notes

Table 2, Row 4 (`document.tex`, line 808) prints the Matérn kernel formula as
$\frac{2^{1-\nu}}{\Gamma(\nu)}\bigl(\frac{\sqrt{2\nu}\|x - y\|}{\sigma}\bigr)
K_\nu\bigl(\frac{\sqrt{2\nu}\|x - y\|}{\sigma}\bigr)$, omitting the exponent $\nu$ on the power
prefactor $\bigl(\frac{\sqrt{2\nu}\|x - y\|}{\sigma}\bigr)^\nu$ (and leaving the removable
diagonal value `1` at $x = y$ implicit). While the printed expression agrees with the Matérn
kernel off the diagonal when $\nu = 1$ (`literalTable2MaternOffDiag_one_eq_paperMaternKernel`),
at $\nu = 1 / 2$ and $\sigma = 1$ on `EuclideanSpace ℝ (Fin 1)` it evaluates at `x = 0` and
`y = euclideanFinOneEquiv.symm 4` to `2 * exp (-4)` rather than the genuine exponential Matérn
value `exp (-4)` (`literalTable2MaternOffDiag_one_half_ne_paperMaternKernel`).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology ComplexConjugate
open scoped RealInnerProductSpace

namespace Papers.arxiv_1901_00833

/-! ### 1. Euclidean and 1D Matérn Kernels & Off-Diagonal Bessel-$K_\nu$ Formula -/

/-- Euclidean Matérn kernel of smoothness `ν` and length-scale `σ` on
`EuclideanSpace ℝ (Fin d)`, defined via `Real.maternKernel ν (√(2ν) / σ)`. -/
noncomputable def paperMaternKernel {d : ℕ} (ν σ : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.maternKernel ν (Real.sqrt (2 * ν) / σ) x y

lemma paperMaternKernel_def {d : ℕ} (ν σ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    paperMaternKernel ν σ x y = Real.maternKernel ν (Real.sqrt (2 * ν) / σ) x y := by rfl

@[simp, grind =]
theorem paperMaternKernel_self {d : ℕ} (ν σ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    paperMaternKernel ν σ x x = 1 := by
  simp [paperMaternKernel_def]

theorem paperMaternKernel_symm {d : ℕ} (ν σ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    paperMaternKernel ν σ x y = paperMaternKernel ν σ y x :=
  Real.maternKernel_symm ν (Real.sqrt (2 * ν) / σ) x y

theorem paperMaternKernel_pos {d : ℕ} {ν σ : ℝ} (hν : 0 < ν) (hσ : 0 < σ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    0 < paperMaternKernel ν σ x y :=
  Real.maternKernel_pos hν (div_pos (Real.sqrt_pos.mpr (by positivity)) hσ) x y

theorem paperMaternKernel_le_one {d : ℕ} {ν σ : ℝ} (hν : 0 < ν) (hσ : 0 < σ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    paperMaternKernel ν σ x y ≤ 1 :=
  Real.maternKernel_le_one hν (div_pos (Real.sqrt_pos.mpr (by positivity)) hσ) x y

theorem continuous_paperMaternKernel {d : ℕ} {ν σ : ℝ} (hν : 0 < ν) (hσ : 0 < σ) :
    Continuous (Function.uncurry (paperMaternKernel ν σ (d := d))) :=
  Real.continuous_maternKernel hν (div_pos (Real.sqrt_pos.mpr (by positivity)) hσ)

/-- Off-diagonal modified Bessel-$K_\nu$ formula for `paperMaternKernel` (`x ≠ y`). -/
theorem paperMaternKernel_of_ne {d : ℕ} (ν σ : ℝ) {x y : EuclideanSpace ℝ (Fin d)}
    (hxy : x ≠ y) :
    paperMaternKernel ν σ x y =
      (2 ^ (1 - ν) / Real.Gamma ν) * (Real.sqrt (2 * ν) * ‖x - y‖ / σ) ^ ν *
        Real.besselK ν (Real.sqrt (2 * ν) * ‖x - y‖ / σ) := by
  rw [paperMaternKernel_def, Real.maternKernel_def,
    Real.maternCorrelation_of_ne_zero ν _ (sub_ne_zero.mpr hxy)]
  have harg : Real.sqrt (2 * ν) / σ * ‖x - y‖ = Real.sqrt (2 * ν) * ‖x - y‖ / σ :=
    div_mul_eq_mul_div _ _ _
  rw [harg]

/-- Closed-form exponential specialization of `paperMaternKernel` at smoothness `ν = 1 / 2`
(`0 < σ`). -/
theorem paperMaternKernel_one_half {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    paperMaternKernel (1 / 2) σ x y = Real.exp (-‖x - y‖ / σ) := by
  have hscale : Real.sqrt (2 * (1 / 2 : ℝ)) / σ = 1 / σ := by
    rw [show (2 : ℝ) * (1 / 2 : ℝ) = 1 by ring, Real.sqrt_one]
  rw [paperMaternKernel_def, Real.maternKernel_def, hscale,
    Real.maternCorrelation_one_half (one_div_pos.mpr hσ)]
  congr 1; ring

/-- Univariate Matérn kernel of smoothness `ν` and length-scale `σ` on `ℝ`. -/
noncomputable def realPaperMaternKernel (ν σ : ℝ) (x y : ℝ) : ℝ :=
  Real.maternKernel ν (Real.sqrt (2 * ν) / σ)
    (euclideanFinOneEquiv.symm x) (euclideanFinOneEquiv.symm y)

lemma realPaperMaternKernel_def (ν σ : ℝ) (x y : ℝ) :
    realPaperMaternKernel ν σ x y =
      Real.maternKernel ν (Real.sqrt (2 * ν) / σ)
        (euclideanFinOneEquiv.symm x) (euclideanFinOneEquiv.symm y) := by rfl

lemma realPaperMaternKernel_eq_paperMaternKernel (ν σ : ℝ) (x y : ℝ) :
    realPaperMaternKernel ν σ x y =
      paperMaternKernel ν σ (euclideanFinOneEquiv.symm x) (euclideanFinOneEquiv.symm y) := by
  rfl

@[simp, grind =]
theorem realPaperMaternKernel_self (ν σ : ℝ) (x : ℝ) :
    realPaperMaternKernel ν σ x x = 1 := by
  simp [realPaperMaternKernel_def]

theorem realPaperMaternKernel_symm (ν σ : ℝ) (x y : ℝ) :
    realPaperMaternKernel ν σ x y = realPaperMaternKernel ν σ y x :=
  Real.maternKernel_symm ν (Real.sqrt (2 * ν) / σ)
    (euclideanFinOneEquiv.symm x) (euclideanFinOneEquiv.symm y)

theorem realPaperMaternKernel_pos {ν σ : ℝ} (hν : 0 < ν) (hσ : 0 < σ) (x y : ℝ) :
    0 < realPaperMaternKernel ν σ x y :=
  paperMaternKernel_pos hν hσ (euclideanFinOneEquiv.symm x) (euclideanFinOneEquiv.symm y)

theorem realPaperMaternKernel_le_one {ν σ : ℝ} (hν : 0 < ν) (hσ : 0 < σ) (x y : ℝ) :
    realPaperMaternKernel ν σ x y ≤ 1 :=
  paperMaternKernel_le_one hν hσ (euclideanFinOneEquiv.symm x) (euclideanFinOneEquiv.symm y)

theorem continuous_realPaperMaternKernel {ν σ : ℝ} (hν : 0 < ν) (hσ : 0 < σ) :
    Continuous (Function.uncurry (realPaperMaternKernel ν σ)) :=
  (continuous_paperMaternKernel (d := 1) hν hσ).comp
    ((euclideanFinOneEquiv.symm.continuous.comp continuous_fst).prodMk
      (euclideanFinOneEquiv.symm.continuous.comp continuous_snd))

/-- Off-diagonal modified Bessel-$K_\nu$ formula for 1D `realPaperMaternKernel` (`x ≠ y`). -/
theorem realPaperMaternKernel_of_ne (ν σ : ℝ) {x y : ℝ} (hxy : x ≠ y) :
    realPaperMaternKernel ν σ x y =
      (2 ^ (1 - ν) / Real.Gamma ν) * (Real.sqrt (2 * ν) * |x - y| / σ) ^ ν *
        Real.besselK ν (Real.sqrt (2 * ν) * |x - y| / σ) := by
  have hne : euclideanFinOneEquiv.symm x ≠ euclideanFinOneEquiv.symm y :=
    fun h ↦ hxy (euclideanFinOneEquiv.symm.injective h)
  have hnorm : ‖euclideanFinOneEquiv.symm x - euclideanFinOneEquiv.symm y‖ = |x - y| := by
    rw [← map_sub, euclideanFinOneEquiv.symm.norm_map, Real.norm_eq_abs]
  rw [realPaperMaternKernel_eq_paperMaternKernel, paperMaternKernel_of_ne ν σ hne, hnorm]

/-! ### 2. Spectral MMD Representation, Positive Definiteness & Characteristic Property -/

/-- **Bochner spectral representation of Matérn MMD**: for `0 < ν`, `0 < σ`, and probability
measures `P, Q` on `EuclideanSpace ℝ (Fin d)`, `mmdSq (paperMaternKernel ν σ) P Q` equals the
squared characteristic-function distance integrated against `Real.maternSpectralDensity`. -/
theorem mmdSq_paperMaternKernel_eq_integral_maternSpectralDensity {d : ℕ} {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    mmdSq (paperMaternKernel ν σ) P Q =
      ∫ ω : EuclideanSpace ℝ (Fin d),
        ‖MeasureTheory.charFun P ω - MeasureTheory.charFun Q ω‖ ^ 2 *
          Real.maternSpectralDensity d ν (Real.sqrt (2 * ν) / σ) ω := by
  let a : ℝ := Real.sqrt (2 * ν) / σ
  have ha : 0 < a := div_pos (Real.sqrt_pos.mpr (by positivity)) hσ
  let f : EuclideanSpace ℝ (Fin d) → ℝ := Real.maternSpectralDensity d ν a
  have hf_pos : ∀ ω, 0 < f ω := Real.maternSpectralDensity_pos d hν ha
  have hf_cont : Continuous f := Real.continuous_maternSpectralDensity d ν ha
  have hf_int : Integrable f volume := by
    simpa [f, finrank_euclideanSpace_fin] using
      Real.integrable_maternSpectralDensity (E := EuclideanSpace ℝ (Fin d)) hν ha
  let Ψ : EuclideanSpace ℝ (Fin d) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℂ :=
    fun q ↦ (Complex.exp ((⟪q.2.1, q.1⟫ : ℂ) * Complex.I) *
      conj (Complex.exp ((⟪q.2.2, q.1⟫ : ℂ) * Complex.I))) * (f q.1 : ℂ)
  have hΨ_cont : Continuous Ψ := by
    refine Continuous.mul ?_ (Complex.continuous_ofReal.comp (hf_cont.comp continuous_fst))
    refine Continuous.mul ?_ ?_
    · exact Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          (continuous_snd.fst.inner continuous_fst)).mul continuous_const)
    · exact Complex.continuous_conj.comp
        (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp
            (continuous_snd.snd.inner continuous_fst)).mul continuous_const))
  have hpair : ∀ (μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin d)))
      [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂],
      Integrable (fun ω ↦
        (MeasureTheory.charFun μ₁ ω * conj (MeasureTheory.charFun μ₂ ω)).re * f ω) volume ∧
      (∫ x, ∫ y, paperMaternKernel ν σ x y ∂μ₂ ∂μ₁) =
        ∫ ω, (MeasureTheory.charFun μ₁ ω * conj (MeasureTheory.charFun μ₂ ω)).re * f ω := by
    intro μ₁ μ₂ _ _
    have hΨ_int : Integrable Ψ (volume.prod (μ₁.prod μ₂)) := by
      refine (hf_int.comp_fst (μ₁.prod μ₂)).mono' hΨ_cont.aestronglyMeasurable
        (ae_of_all _ fun q ↦ ?_)
      simp only [Ψ, norm_mul, RCLike.norm_conj, Complex.norm_exp_ofReal_mul_I, one_mul,
        Complex.norm_real, Real.norm_of_nonneg (hf_pos q.1).le]
      exact le_rfl
    have hs_xy : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        (∫ ω, Ψ (ω, p)) = (paperMaternKernel ν σ p.1 p.2 : ℂ) := fun p ↦ by
      have heq : (fun ω : EuclideanSpace ℝ (Fin d) ↦ Ψ (ω, p)) =
          fun ω ↦ Complex.exp ((⟪ω, p.1 - p.2⟫ : ℂ) * Complex.I) * (f ω : ℂ) :=
        funext fun ω ↦ by
          simp only [Ψ, ← Complex.exp_conj, ← Complex.exp_add]
          congr 1; congr 1
          rw [map_mul, Complex.conj_ofReal, Complex.conj_I, real_inner_comm (p.1 - p.2) ω,
            inner_sub_left p.1 p.2 ω, Complex.ofReal_sub]
          ring
      rw [heq, Real.integral_cexp_inner_mul_maternSpectralDensity_euclideanSpace d hν ha,
        paperMaternKernel_def, Real.maternKernel_def]
    have hs_ω : ∀ ω : EuclideanSpace ℝ (Fin d),
        (∫ p, Ψ (ω, p) ∂(μ₁.prod μ₂)) =
          (MeasureTheory.charFun μ₁ ω * conj (MeasureTheory.charFun μ₂ ω)) * (f ω : ℂ) :=
      fun ω ↦ by
        simp only [Ψ]
        rw [integral_mul_const,
          integral_prod_mul (f := fun x : EuclideanSpace ℝ (Fin d) ↦
              Complex.exp ((⟪x, ω⟫ : ℂ) * Complex.I))
            (g := fun y : EuclideanSpace ℝ (Fin d) ↦
              conj (Complex.exp ((⟪y, ω⟫ : ℂ) * Complex.I))),
          ← MeasureTheory.charFun_apply, integral_conj, ← MeasureTheory.charFun_apply]
    have hC_int : Integrable
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (paperMaternKernel ν σ p.1 p.2 : ℂ))
        (μ₁.prod μ₂) :=
      hΨ_int.integral_prod_right.congr (ae_of_all _ hs_xy)
    have hω_int : Integrable (fun ω : EuclideanSpace ℝ (Fin d) ↦
        (MeasureTheory.charFun μ₁ ω * conj (MeasureTheory.charFun μ₂ ω)) * (f ω : ℂ)) volume :=
      hΨ_int.integral_prod_left.congr (ae_of_all _ hs_ω)
    have hre := congrArg Complex.reCLM
      ((integral_congr_ae (ae_of_all _ fun p ↦ (hs_xy p).symm)).trans
        (((integral_prod_symm Ψ hΨ_int).symm.trans (integral_prod Ψ hΨ_int)).trans
          (integral_congr_ae (ae_of_all _ hs_ω))))
    rw [← Complex.reCLM.integral_comp_comm hC_int,
      ← Complex.reCLM.integral_comp_comm hω_int] at hre
    have hre_ω : (fun ω : EuclideanSpace ℝ (Fin d) ↦
          Complex.reCLM
            ((MeasureTheory.charFun μ₁ ω * conj (MeasureTheory.charFun μ₂ ω)) * (f ω : ℂ))) =
        fun ω ↦ (MeasureTheory.charFun μ₁ ω * conj (MeasureTheory.charFun μ₂ ω)).re * f ω :=
      funext fun ω ↦ by simp [Complex.reCLM_apply, Complex.mul_re]
    have hre_int : Integrable (fun ω ↦
        (MeasureTheory.charFun μ₁ ω * conj (MeasureTheory.charFun μ₂ ω)).re * f ω) volume :=
      (Complex.reCLM.integrable_comp hω_int).congr (ae_of_all _ fun ω ↦ congrFun hre_ω ω)
    refine ⟨hre_int, ?_⟩
    exact (integral_prod (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      paperMaternKernel ν σ p.1 p.2) (Complex.reCLM.integrable_comp hC_int)).symm.trans
        (hre.trans (integral_congr_ae (ae_of_all _ fun ω ↦ congrFun hre_ω ω)))
  obtain ⟨hPP_int, hPP⟩ := hpair P P
  obtain ⟨hQQ_int, hQQ⟩ := hpair Q Q
  obtain ⟨hPQ_int, hPQ⟩ := hpair P Q
  have h12 : Integrable (fun ω ↦
      (MeasureTheory.charFun P ω * conj (MeasureTheory.charFun P ω)).re * f ω +
      (MeasureTheory.charFun Q ω * conj (MeasureTheory.charFun Q ω)).re * f ω) volume :=
    hPP_int.add hQQ_int
  rw [mmdSq_def, hPP, hQQ, hPQ, ← integral_add hPP_int hQQ_int, ← integral_const_mul,
    ← integral_sub h12 (hPQ_int.const_mul 2)]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  have hnorm : ‖MeasureTheory.charFun P ω - MeasureTheory.charFun Q ω‖ ^ 2 =
      (MeasureTheory.charFun P ω * conj (MeasureTheory.charFun P ω)).re +
      (MeasureTheory.charFun Q ω * conj (MeasureTheory.charFun Q ω)).re -
      2 * (MeasureTheory.charFun P ω * conj (MeasureTheory.charFun Q ω)).re := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub,
      Complex.mul_conj, Complex.mul_conj, Complex.ofReal_re, Complex.ofReal_re]
  rw [hnorm]; ring

/-- Positive semidefiniteness of `paperMaternKernel ν σ` (`0 < ν`, `0 < σ`). -/
theorem posSemidef_paperMaternKernel {d : ℕ} {ν σ : ℝ} (hν : 0 < ν) (hσ : 0 < σ) :
    Matrix.PosSemidef (paperMaternKernel ν σ (d := d)) :=
  Real.posSemidef_maternKernel (E := EuclideanSpace ℝ (Fin d)) hν
    (div_pos (Real.sqrt_pos.mpr (by positivity)) hσ)

/-- **Euclidean Matérn kernel is characteristic**: for `0 < ν` and `0 < σ`, `paperMaternKernel ν σ`
is positive semidefinite and satisfies `mmdSq (paperMaternKernel ν σ) P Q = 0 ↔ P = Q` for all
probability measures `P, Q` on `EuclideanSpace ℝ (Fin d)`. -/
theorem isCharacteristicKernel_paperMaternKernel {d : ℕ} {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) :
    IsCharacteristicKernel (paperMaternKernel ν σ (d := d)) := by
  rw [isCharacteristicKernel_iff]
  refine ⟨posSemidef_paperMaternKernel hν hσ, fun P Q _ _ ↦
    ⟨fun h0 ↦ ?_, fun h ↦ h ▸ mmdSq_self _ P⟩⟩
  let a : ℝ := Real.sqrt (2 * ν) / σ
  have ha : 0 < a := div_pos (Real.sqrt_pos.mpr (by positivity)) hσ
  let f : EuclideanSpace ℝ (Fin d) → ℝ := Real.maternSpectralDensity d ν a
  have hf_pos : ∀ ω, 0 < f ω := Real.maternSpectralDensity_pos d hν ha
  have hf_cont : Continuous f := Real.continuous_maternSpectralDensity d ν ha
  have hf_int : Integrable f volume := by
    simpa [f, finrank_euclideanSpace_fin] using
      Real.integrable_maternSpectralDensity (E := EuclideanSpace ℝ (Fin d)) hν ha
  let G : EuclideanSpace ℝ (Fin d) → ℝ := fun ω ↦
    ‖MeasureTheory.charFun P ω - MeasureTheory.charFun Q ω‖ ^ 2 * f ω
  have hG_nn : ∀ ω, 0 ≤ G ω := fun ω ↦ mul_nonneg (sq_nonneg _) (hf_pos ω).le
  have hG_cont : Continuous G :=
    ((((MeasureTheory.continuous_charFun (μ := P)).sub
      (MeasureTheory.continuous_charFun (μ := Q))).norm).pow 2).mul hf_cont
  have hG_int : Integrable G volume := by
    refine (hf_int.const_mul 4).mono' hG_cont.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (hG_nn ω)]
    have hle2 : ‖MeasureTheory.charFun P ω - MeasureTheory.charFun Q ω‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by
        linarith [MeasureTheory.norm_charFun_le_one (μ := P) ω,
          MeasureTheory.norm_charFun_le_one (μ := Q) ω])
    have hsq4 : ‖MeasureTheory.charFun P ω - MeasureTheory.charFun Q ω‖ ^ 2 ≤ 4 := by
      nlinarith [norm_nonneg (MeasureTheory.charFun P ω - MeasureTheory.charFun Q ω)]
    exact mul_le_mul_of_nonneg_right hsq4 (hf_pos ω).le
  rw [mmdSq_paperMaternKernel_eq_integral_maternSpectralDensity hν hσ P Q] at h0
  have hGez : G = 0 := Measure.eq_of_ae_eq
    ((integral_eq_zero_iff_of_nonneg hG_nn hG_int).mp h0) hG_cont continuous_const
  refine Measure.ext_of_charFun (funext fun ω ↦ ?_)
  have hω0 : G ω = 0 := congrFun hGez ω
  have hsq0 : ‖MeasureTheory.charFun P ω - MeasureTheory.charFun Q ω‖ ^ 2 = 0 :=
    (mul_eq_zero.mp hω0).resolve_right (hf_pos ω).ne'
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))

/-- Positive semidefiniteness of 1D `realPaperMaternKernel ν σ` (`0 < ν`, `0 < σ`). -/
theorem posSemidef_realPaperMaternKernel {ν σ : ℝ} (hν : 0 < ν) (hσ : 0 < σ) :
    Matrix.PosSemidef (realPaperMaternKernel ν σ) :=
  (posSemidef_paperMaternKernel (d := 1) hν hσ).submatrix euclideanFinOneEquiv.symm

/-- **Univariate Matérn kernel is characteristic** on `ℝ` (`0 < ν`, `0 < σ`). -/
theorem isCharacteristicKernel_realPaperMaternKernel {ν σ : ℝ} (hν : 0 < ν) (hσ : 0 < σ) :
    IsCharacteristicKernel (realPaperMaternKernel ν σ) := by
  rw [isCharacteristicKernel_iff]
  refine ⟨posSemidef_realPaperMaternKernel hν hσ, fun P Q hP hQ ↦
    ⟨fun h0 ↦ ?_, fun h ↦ h ▸ mmdSq_self _ P⟩⟩
  let e := euclideanFinOneEquiv.symm
  have hm := e.isometry.isClosedEmbedding.measurableEmbedding
  have he_meas : Measurable e := e.continuous.measurable
  have hPe : IsProbabilityMeasure (P.map e) :=
    (Measure.isProbabilityMeasure_map_iff he_meas.aemeasurable).mpr hP
  have hQe : IsProbabilityMeasure (Q.map e) :=
    (Measure.isProbabilityMeasure_map_iff he_meas.aemeasurable).mpr hQ
  have hpair_eq : ∀ μ₁ μ₂ : Measure ℝ,
      (∫ x, ∫ y, realPaperMaternKernel ν σ x y ∂μ₂ ∂μ₁) =
        ∫ x, ∫ y, paperMaternKernel ν σ x y ∂(μ₂.map e) ∂(μ₁.map e) := fun μ₁ μ₂ ↦ by
    rw [hm.integral_map]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [hm.integral_map]
    exact integral_congr_ae (ae_of_all _ fun y ↦ rfl)
  have hmmd_eq : mmdSq (realPaperMaternKernel ν σ) P Q =
      mmdSq (paperMaternKernel ν σ) (P.map e) (Q.map e) := by
    rw [mmdSq_def, mmdSq_def, hpair_eq P P, hpair_eq Q Q, hpair_eq P Q]
  rw [hmmd_eq] at h0
  have hmap_eq : P.map e = Q.map e :=
    ((isCharacteristicKernel_iff.mp
      (isCharacteristicKernel_paperMaternKernel (d := 1) hν hσ)).2
      (P.map e) (Q.map e) hPe hQe).mp h0
  have hinv : ∀ μ : Measure ℝ, (μ.map e).map euclideanFinOneEquiv = μ := fun μ ↦ by
    rw [Measure.map_map euclideanFinOneEquiv.continuous.measurable he_meas]
    simp [e]
  calc P = (P.map e).map euclideanFinOneEquiv := (hinv P).symm
    _ = (Q.map e).map euclideanFinOneEquiv := by rw [hmap_eq]
    _ = Q := hinv Q

/-! ### 3. Uncensored Strong Consistency for Sample Matérn MMD $V$- and $U$-Statistics -/

/-- Strong almost-sure consistency along `atTop ×ˢ atTop` of `uncensoredMmdVStat` for
`paperMaternKernel ν σ` (`0 < ν`, `0 < σ`). -/
theorem tendsto_ae_uncensoredMmdVStat_paperMaternKernel {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {d : ℕ} {ν σ : ℝ} (hν : 0 < ν) (hσ : 0 < σ)
    {P₀ P₁ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {X₀ X₁ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hX₀_law : ∀ i, HasLaw (X₀ i) P₀ μ) (hX₀_indep : Pairwise fun i i' ↦ IndepFun (X₀ i) (X₀ i') μ)
    (hX₁_law : ∀ j, HasLaw (X₁ j) P₁ μ)
    (hX₁_indep : Pairwise fun j j' ↦ IndepFun (X₁ j) (X₁ j') μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun p : ℕ × ℕ ↦
      uncensoredMmdVStat (paperMaternKernel ν σ)
        (fun i : Fin p.1 ↦ X₀ i ω) (fun j : Fin p.2 ↦ X₁ j ω))
      (atTop ×ˢ atTop) (𝓝 (mmdSq (paperMaternKernel ν σ) P₀ P₁)) :=
  tendsto_ae_uncensoredMmdVStat_of_bounded hX₀_law hX₀_indep hX₁_law hX₁_indep
    (paperMaternKernel ν σ) (continuous_paperMaternKernel hν hσ) zero_le_one
    fun x y ↦ by
      rw [abs_of_nonneg (paperMaternKernel_pos hν hσ x y).le]
      exact paperMaternKernel_le_one hν hσ x y

/-- Strong almost-sure consistency along `atTop ×ˢ atTop` of `uncensoredMmdUStat` for
`paperMaternKernel ν σ` (`0 < ν`, `0 < σ`). -/
theorem tendsto_ae_uncensoredMmdUStat_paperMaternKernel {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {d : ℕ} {ν σ : ℝ} (hν : 0 < ν) (hσ : 0 < σ)
    {P₀ P₁ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {X₀ X₁ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hX₀_law : ∀ i, HasLaw (X₀ i) P₀ μ) (hX₀_indep : Pairwise fun i i' ↦ IndepFun (X₀ i) (X₀ i') μ)
    (hX₁_law : ∀ j, HasLaw (X₁ j) P₁ μ)
    (hX₁_indep : Pairwise fun j j' ↦ IndepFun (X₁ j) (X₁ j') μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun p : ℕ × ℕ ↦
      uncensoredMmdUStat (paperMaternKernel ν σ)
        (fun i : Fin p.1 ↦ X₀ i ω) (fun j : Fin p.2 ↦ X₁ j ω))
      (atTop ×ˢ atTop) (𝓝 (mmdSq (paperMaternKernel ν σ) P₀ P₁)) :=
  tendsto_ae_uncensoredMmdUStat_of_bounded hX₀_law hX₀_indep hX₁_law hX₁_indep
    (paperMaternKernel ν σ) (continuous_paperMaternKernel hν hσ) zero_le_one
    fun x y ↦ by
      rw [abs_of_nonneg (paperMaternKernel_pos hν hσ x y).le]
      exact paperMaternKernel_le_one hν hσ x y

/-- Strong almost-sure consistency along `atTop ×ˢ atTop` of `uncensoredMmdVStat` for 1D
`realPaperMaternKernel ν σ` (`0 < ν`, `0 < σ`). -/
theorem tendsto_ae_uncensoredMmdVStat_realPaperMaternKernel {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ν σ : ℝ} (hν : 0 < ν) (hσ : 0 < σ)
    {P₀ P₁ : Measure ℝ} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] {X₀ X₁ : ℕ → Ω → ℝ}
    (hX₀_law : ∀ i, HasLaw (X₀ i) P₀ μ) (hX₀_indep : Pairwise fun i i' ↦ IndepFun (X₀ i) (X₀ i') μ)
    (hX₁_law : ∀ j, HasLaw (X₁ j) P₁ μ)
    (hX₁_indep : Pairwise fun j j' ↦ IndepFun (X₁ j) (X₁ j') μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun p : ℕ × ℕ ↦
      uncensoredMmdVStat (realPaperMaternKernel ν σ)
        (fun i : Fin p.1 ↦ X₀ i ω) (fun j : Fin p.2 ↦ X₁ j ω))
      (atTop ×ˢ atTop) (𝓝 (mmdSq (realPaperMaternKernel ν σ) P₀ P₁)) :=
  tendsto_ae_uncensoredMmdVStat_of_bounded hX₀_law hX₀_indep hX₁_law hX₁_indep
    (realPaperMaternKernel ν σ) (continuous_realPaperMaternKernel hν hσ) zero_le_one
    fun x y ↦ by
      rw [abs_of_nonneg (realPaperMaternKernel_pos hν hσ x y).le]
      exact realPaperMaternKernel_le_one hν hσ x y

/-- Strong almost-sure consistency along `atTop ×ˢ atTop` of `uncensoredMmdUStat` for 1D
`realPaperMaternKernel ν σ` (`0 < ν`, `0 < σ`). -/
theorem tendsto_ae_uncensoredMmdUStat_realPaperMaternKernel {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ν σ : ℝ} (hν : 0 < ν) (hσ : 0 < σ)
    {P₀ P₁ : Measure ℝ} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] {X₀ X₁ : ℕ → Ω → ℝ}
    (hX₀_law : ∀ i, HasLaw (X₀ i) P₀ μ) (hX₀_indep : Pairwise fun i i' ↦ IndepFun (X₀ i) (X₀ i') μ)
    (hX₁_law : ∀ j, HasLaw (X₁ j) P₁ μ)
    (hX₁_indep : Pairwise fun j j' ↦ IndepFun (X₁ j) (X₁ j') μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun p : ℕ × ℕ ↦
      uncensoredMmdUStat (realPaperMaternKernel ν σ)
        (fun i : Fin p.1 ↦ X₀ i ω) (fun j : Fin p.2 ↦ X₁ j ω))
      (atTop ×ˢ atTop) (𝓝 (mmdSq (realPaperMaternKernel ν σ) P₀ P₁)) :=
  tendsto_ae_uncensoredMmdUStat_of_bounded hX₀_law hX₀_indep hX₁_law hX₁_indep
    (realPaperMaternKernel ν σ) (continuous_realPaperMaternKernel hν hσ) zero_le_one
    fun x y ↦ by
      rw [abs_of_nonneg (realPaperMaternKernel_pos hν hσ x y).le]
      exact realPaperMaternKernel_le_one hν hσ x y

/-! ### 4. Table 2, Row 4 Off-Diagonal Exponent Discrepancy Analysis -/

/-- Off-diagonal Bessel-$K_\nu$ expression
$\frac{2^{1-\nu}}{\Gamma(\nu)}\bigl(\frac{\sqrt{2\nu}\|x-y\|}{\sigma}\bigr)
K_\nu\bigl(\frac{\sqrt{2\nu}\|x-y\|}{\sigma}\bigr)$ in which the smoothness exponent $\nu$ on the
power prefactor $\bigl(\frac{\sqrt{2\nu}\|x-y\|}{\sigma}\bigr)^\nu$ is replaced by $1$. -/
noncomputable def literalTable2MaternOffDiag {d : ℕ} (ν σ : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (2 ^ (1 - ν) / Real.Gamma ν) * (Real.sqrt (2 * ν) * ‖x - y‖ / σ) *
    Real.besselK ν (Real.sqrt (2 * ν) * ‖x - y‖ / σ)

lemma literalTable2MaternOffDiag_def {d : ℕ} (ν σ : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    literalTable2MaternOffDiag ν σ x y =
      (2 ^ (1 - ν) / Real.Gamma ν) * (Real.sqrt (2 * ν) * ‖x - y‖ / σ) *
        Real.besselK ν (Real.sqrt (2 * ν) * ‖x - y‖ / σ) := by rfl

/-- At smoothness `ν = 1`, the omitted exponent is `1`, so `literalTable2MaternOffDiag 1 σ x y`
agrees with `paperMaternKernel 1 σ x y` at all distinct points `x ≠ y`. -/
theorem literalTable2MaternOffDiag_one_eq_paperMaternKernel {d : ℕ} (σ : ℝ)
    {x y : EuclideanSpace ℝ (Fin d)} (hxy : x ≠ y) :
    literalTable2MaternOffDiag 1 σ x y = paperMaternKernel 1 σ x y := by
  rw [literalTable2MaternOffDiag_def, paperMaternKernel_of_ne 1 σ hxy, Real.rpow_one]

/-- Exact multiplicative discrepancy factor between `literalTable2MaternOffDiag` and
`paperMaternKernel` off the diagonal (`0 < ν`, `0 < σ`, `x ≠ y`):
`literalTable2MaternOffDiag ν σ x y = (√(2ν) ‖x - y‖ / σ)^(1 - ν) * paperMaternKernel ν σ x y`. -/
theorem literalTable2MaternOffDiag_eq_rpow_mul_paperMaternKernel {d : ℕ} {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) {x y : EuclideanSpace ℝ (Fin d)} (hxy : x ≠ y) :
    literalTable2MaternOffDiag ν σ x y =
      (Real.sqrt (2 * ν) * ‖x - y‖ / σ) ^ (1 - ν) * paperMaternKernel ν σ x y := by
  set z : ℝ := Real.sqrt (2 * ν) * ‖x - y‖ / σ
  have hz : 0 < z := div_pos
    (mul_pos (Real.sqrt_pos.mpr (by positivity)) (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))) hσ
  have hz_split : z = z ^ (1 - ν) * z ^ ν := by
    calc z = z ^ (1 : ℝ) := (Real.rpow_one z).symm
      _ = z ^ ((1 - ν) + ν) := by congr 1; ring
      _ = z ^ (1 - ν) * z ^ ν := Real.rpow_add hz (1 - ν) ν
  rw [literalTable2MaternOffDiag_def, paperMaternKernel_of_ne ν σ hxy]
  change (2 ^ (1 - ν) / Real.Gamma ν) * z * Real.besselK ν z =
    z ^ (1 - ν) * ((2 ^ (1 - ν) / Real.Gamma ν) * z ^ ν * Real.besselK ν z)
  rw [congrArg (fun t ↦ (2 ^ (1 - ν) / Real.Gamma ν) * t * Real.besselK ν z) hz_split]
  ring

/-- Concrete counterexample on `EuclideanSpace ℝ (Fin 1)` at `ν = 1 / 2`, `σ = 1`, `x = 0`, and
`y = euclideanFinOneEquiv.symm 4`: `paperMaternKernel (1 / 2) 1 x y = exp (-4)` whereas
`literalTable2MaternOffDiag (1 / 2) 1 x y = 2 * exp (-4)`, so the literal printed expression
differs from the Matérn kernel at distinct points. -/
theorem literalTable2MaternOffDiag_one_half_ne_paperMaternKernel :
    let x : EuclideanSpace ℝ (Fin 1) := 0
    let y : EuclideanSpace ℝ (Fin 1) := euclideanFinOneEquiv.symm 4
    x ≠ y ∧
      paperMaternKernel (1 / 2) 1 x y = Real.exp (-4) ∧
      literalTable2MaternOffDiag (1 / 2) 1 x y = 2 * Real.exp (-4) ∧
      literalTable2MaternOffDiag (1 / 2) 1 x y ≠ paperMaternKernel (1 / 2) 1 x y := by
  intro x y
  have hnorm : ‖x - y‖ = 4 := by
    change ‖(0 : EuclideanSpace ℝ (Fin 1)) - euclideanFinOneEquiv.symm 4‖ = 4
    rw [zero_sub, norm_neg, euclideanFinOneEquiv.symm.norm_map, Real.norm_eq_abs]
    norm_num
  have hxy : x ≠ y := fun h ↦ by
    rw [h, sub_self, norm_zero] at hnorm
    norm_num at hnorm
  have hker : paperMaternKernel (1 / 2) 1 x y = Real.exp (-4) := by
    rw [paperMaternKernel_one_half zero_lt_one x y, hnorm, div_one]
  have hlit : literalTable2MaternOffDiag (1 / 2) 1 x y = 2 * Real.exp (-4) := by
    rw [literalTable2MaternOffDiag_eq_rpow_mul_paperMaternKernel (by norm_num) zero_lt_one hxy,
      hker, hnorm]
    have h4 : (Real.sqrt (2 * (1 / 2 : ℝ)) * 4 / 1) ^ (1 - (1 / 2 : ℝ)) = 2 := by
      rw [show (2 : ℝ) * (1 / 2 : ℝ) = 1 by ring, Real.sqrt_one, one_mul, div_one,
        show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, ← Real.sqrt_eq_rpow,
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]
  refine ⟨hxy, hker, hlit, ?_⟩
  rw [hlit, hker]
  linarith [Real.exp_pos (-4)]

end Papers.arxiv_1901_00833

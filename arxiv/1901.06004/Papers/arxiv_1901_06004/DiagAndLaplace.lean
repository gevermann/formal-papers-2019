module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qifu Zheng, "Generalized Watson Transforms
   II: The Complementary Series of GL(2, R)", arXiv:1901.06004 (v1),
   https://arxiv.org/abs/1901.06004. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Papers.arxiv_1901_06004.PittInequality
public import Papers.arxiv_1901_06004.SubgroupsAndPi

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Precomposition
import TauCeti.MeasureTheory.Integral.RpowLaplace
import TauCeti.Probability.Moments.LaplaceDeterminacy.Basic

/-!
# Diagonal Unitary Representation $R$ and Laplace--Gaussian Uniqueness

This module formalizes the unitary representation $R$ of the diagonal subgroup
$D \le \mathrm{GL}(2, \mathbb{R})$ on
$H_{\mathrm{Re}(s)} = L^2(\mathbb{R}, |x|^{-\mathrm{Re}(s)}\,dx)$
and its closed even/odd subrepresentations $H_{\mathrm{Re}(s)}^\pm$, together with Laplace
transform uniqueness on $(0, \infty)$ and even Gaussian orthogonality on $\mathbb{R}$, supporting
Sections 4--5 of Qifu Zheng, *"Generalized Watson Transforms II: The Complementary Series of
$\mathrm{GL}(2, \mathbb{R})$"* (`arXiv:1901.06004v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1901_06004.diagRep`, `Papers.arxiv_1901_06004.isUnitary_diagRep`:
  the unitary representation $R$ of $D$ on $H_{\mathrm{Re}(s)}$.
* `Papers.arxiv_1901_06004.diagRepEven`, `Papers.arxiv_1901_06004.diagRepOdd`,
  `Papers.arxiv_1901_06004.isUnitary_diagRepEven`,
  `Papers.arxiv_1901_06004.isUnitary_diagRepOdd`: restricted unitary subrepresentations on
  $H_{\mathrm{Re}(s)}^+$ and $H_{\mathrm{Re}(s)}^-$.
* `Papers.arxiv_1901_06004.ae_eq_zero_of_laplace_eq_zero_Ioi`,
  `Papers.arxiv_1901_06004.ae_eq_zero_of_even_gaussian_integral_eq_zero`: Laplace transform
  uniqueness on $(0, \infty)$ and even Gaussian orthogonality on $\mathbb{R}$.

## Source correspondence

* `main.tex`, Section 5 (lines 254--261, $R(\gamma)$): `diagRep`,
  `coeFn_diagRep_gammaMatrix`, `isUnitary_diagRep`, `diagRepEven`, `diagRepOdd`,
  `isUnitary_diagRepEven`, `isUnitary_diagRepOdd`.
* `main.tex`, Section 4 (lines 205--213) and Section 5 (lines 323--348):
  `ae_eq_zero_of_laplace_eq_zero_Ioi`, `ae_eq_zero_of_even_gaussian_integral_eq_zero`.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal NNReal InnerProductSpace Real Topology ComplexConjugate

namespace Papers.arxiv_1901_06004

/-! ### 1. Diagonal Unitary Representation $R$ on $H_{\mathrm{Re}(s)}$ and $H_{\mathrm{Re}(s)}^\pm$
-/

private lemma diag_entries_ne_zero (γ : diagonalSubgroup) :
    (γ : GL (Fin 2) ℝ) 0 0 ≠ 0 ∧ (γ : GL (Fin 2) ℝ) 1 1 ≠ 0 := by
  obtain ⟨a, d, hγ⟩ := forall_mem_diagonalSubgroup γ.2
  simp [hγ]

private lemma diag_mul_entries (γ₁ γ₂ : diagonalSubgroup) :
    ((γ₁ * γ₂ : diagonalSubgroup) : GL (Fin 2) ℝ) 0 0 =
        (γ₁ : GL (Fin 2) ℝ) 0 0 * (γ₂ : GL (Fin 2) ℝ) 0 0 ∧
      ((γ₁ * γ₂ : diagonalSubgroup) : GL (Fin 2) ℝ) 1 1 =
        (γ₁ : GL (Fin 2) ℝ) 1 1 * (γ₂ : GL (Fin 2) ℝ) 1 1 := by
  obtain ⟨a₁, d₁, h₁⟩ := forall_mem_diagonalSubgroup γ₁.2
  obtain ⟨a₂, d₂, h₂⟩ := forall_mem_diagonalSubgroup γ₂.2
  have hmul : ((γ₁ * γ₂ : diagonalSubgroup) : GL (Fin 2) ℝ) =
      gammaMatrix (a₁ * a₂) (d₁ * d₂) := by
    change (γ₁ : GL (Fin 2) ℝ) * (γ₂ : GL (Fin 2) ℝ) = _
    rw [h₁, h₂, gammaMatrix_mul]
  rw [hmul, h₁, h₂]
  simp

private lemma map_smul_measureH (σ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    (measureH σ).map (r • ·) = ENNReal.ofReal (|r| ^ (σ - 1)) • measureH σ := by
  have hr_pos : 0 < |r| := abs_pos.mpr hr
  have hemb : MeasurableEmbedding (r • · : ℝ → ℝ) := measurableEmbedding_const_smul₀ hr
  ext E hE
  rw [Measure.map_apply (measurable_const_smul r) hE, smul_apply, smul_eq_mul,
    measureH_def, withDensity_apply _ hE, withDensity_apply _ (measurable_const_smul r hE)]
  let g : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (|r⁻¹ * y| ^ (-σ))
  have hg_comp : ∀ x : ℝ, g (r • x) = ENNReal.ofReal (|x| ^ (-σ)) := fun x ↦ by
    simp only [g, smul_eq_mul, inv_mul_cancel_left₀ hr]
  have hconv : ∫⁻ x in (r • ·) ⁻¹' E, ENNReal.ofReal (|x| ^ (-σ)) =
      ∫⁻ y in E, g y ∂(volume.map (r • ·)) := by
    rw [← lintegral_indicator (measurable_const_smul r hE), ← lintegral_indicator hE,
      lintegral_map (by unfold g; fun_prop) hemb.measurable]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : r * x ∈ E
    · simp only [Set.mem_preimage, smul_eq_mul, hx, Set.indicator_of_mem]
      exact (hg_comp x).symm
    · simp [hx]
  rw [hconv, Measure.map_addHaar_smul volume hr, Module.finrank_self, pow_one,
    Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
  have hpt : ∀ y : ℝ, g y = ENNReal.ofReal (|r| ^ σ) * ENNReal.ofReal (|y| ^ (-σ)) := fun y ↦ by
    dsimp only [g]
    rw [abs_mul, abs_inv, Real.mul_rpow (inv_nonneg.mpr hr_pos.le) (abs_nonneg y),
      Real.inv_rpow hr_pos.le, ← Real.rpow_neg hr_pos.le, neg_neg,
      ENNReal.ofReal_mul (Real.rpow_nonneg hr_pos.le σ)]
  simp_rw [hpt]
  rw [lintegral_const_mul _ (by fun_prop), ← mul_assoc,
    ← ENNReal.ofReal_mul (abs_nonneg r⁻¹)]
  congr 2
  rw [abs_inv, ← Real.rpow_neg_one |r|, ← Real.rpow_add hr_pos]
  congr 1
  ring

private lemma map_smul_measureH_le (σ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    (measureH σ).map (r • ·) ≤ ENNReal.ofReal (|r| ^ (σ - 1)) • measureH σ :=
  (map_smul_measureH σ hr).le

private def scaleMeasureHCLE (σ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    weightedL2H σ ≃L[ℂ] weightedL2H σ :=
  Lp.compEquivOfMapLeSmul ℂ
    (measurable_const_smul r) ENNReal.ofReal_ne_top (map_smul_measureH_le σ hr)
    (measurable_const_smul r⁻¹) ENNReal.ofReal_ne_top (map_smul_measureH_le σ (inv_ne_zero hr))
    (fun x ↦ inv_smul_smul₀ hr x) (fun x ↦ smul_inv_smul₀ hr x)

private lemma coeFn_scaleMeasureHCLE (σ : ℝ) {r : ℝ} (hr : r ≠ 0) (f : weightedL2H σ) :
    ⇑(scaleMeasureHCLE σ hr f) =ᵐ[measureH σ] fun x : ℝ ↦ f (r * x) := by
  rw [scaleMeasureHCLE, Lp.compEquivOfMapLeSmul_apply]
  filter_upwards [Lp.coeFn_compOfMapLeSmul (𝕜 := ℂ) (measurable_const_smul r)
    ENNReal.ofReal_ne_top (map_smul_measureH_le σ hr) f] with x hx
  simpa [Function.comp_apply, smul_eq_mul] using hx

private lemma norm_scaleMeasureHCLE (σ : ℝ) {r : ℝ} (hr : r ≠ 0) (f : weightedL2H σ) :
    ‖scaleMeasureHCLE σ hr f‖ = |r| ^ ((σ - 1) / 2) * ‖f‖ := by
  have hr_pos : 0 < |r| := abs_pos.mpr hr
  have hemb : MeasurableEmbedding (r • · : ℝ → ℝ) := measurableEmbedding_const_smul₀ hr
  have hae : ⇑(scaleMeasureHCLE σ hr f) =ᵐ[measureH σ] (f ∘ (r • ·)) := by
    filter_upwards [coeFn_scaleMeasureHCLE σ hr f] with x hx
    simpa [Function.comp_apply, smul_eq_mul] using hx
  have hhalf : (1 / 2 : ℝ≥0∞).toReal = 1 / 2 := by simp
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hae, ← hemb.eLpNorm_map_measure,
    map_smul_measureH σ hr,
    eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr_pos _)).ne',
    smul_eq_mul, ENNReal.toReal_mul, hhalf, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (by positivity), ← Real.rpow_mul hr_pos.le]
  ring_nf

private def diagPrefactor (s : ℂ) (γ : diagonalSubgroup) : ℂ :=
  (((|(γ : GL (Fin 2) ℝ) 0 0| : ℝ) : ℂ) ^ ((1 - s) / 2)) *
    (((|(γ : GL (Fin 2) ℝ) 1 1| : ℝ) : ℂ) ^ ((s - 1) / 2))

private lemma norm_diagPrefactor (s : ℂ) (γ : diagonalSubgroup) :
    ‖diagPrefactor s γ‖ =
      |((γ : GL (Fin 2) ℝ) 1 1)⁻¹ * (γ : GL (Fin 2) ℝ) 0 0| ^ ((1 - s.re) / 2) := by
  obtain ⟨ha, hd⟩ := diag_entries_ne_zero γ
  have ha_pos : 0 < |(γ : GL (Fin 2) ℝ) 0 0| := abs_pos.mpr ha
  have hd_pos : 0 < |(γ : GL (Fin 2) ℝ) 1 1| := abs_pos.mpr hd
  unfold diagPrefactor
  have hre1 : ((1 - s) / 2).re = (1 - s.re) / 2 := by simp [sub_div]
  have hre2 : ((s - 1) / 2).re = (s.re - 1) / 2 := by simp [sub_div]
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ha_pos,
    Complex.norm_cpow_eq_rpow_re_of_pos hd_pos, hre1, hre2, abs_mul, abs_inv,
    Real.mul_rpow (inv_nonneg.mpr hd_pos.le) ha_pos.le, Real.inv_rpow hd_pos.le,
    ← Real.rpow_neg hd_pos.le]
  have hexp : -((1 - s.re) / 2) = (s.re - 1) / 2 := by ring
  rw [hexp, mul_comm]

private def diagRepCLM (s : ℂ) (γ : diagonalSubgroup) :
    weightedL2H s.re →L[ℂ] weightedL2H s.re :=
  let r := ((γ : GL (Fin 2) ℝ) 1 1)⁻¹ * (γ : GL (Fin 2) ℝ) 0 0
  have hr : r ≠ 0 := mul_ne_zero (inv_ne_zero (diag_entries_ne_zero γ).2)
    (diag_entries_ne_zero γ).1
  diagPrefactor s γ • (scaleMeasureHCLE s.re hr).toContinuousLinearMap

private lemma coeFn_diagRepCLM_measureH (s : ℂ) (γ : diagonalSubgroup) (f : weightedL2H s.re) :
    ⇑(diagRepCLM s γ f) =ᵐ[measureH s.re] fun x : ℝ ↦
      (((|(γ : GL (Fin 2) ℝ) 0 0| : ℝ) : ℂ) ^ ((1 - s) / 2)) *
        (((|(γ : GL (Fin 2) ℝ) 1 1| : ℝ) : ℂ) ^ ((s - 1) / 2)) *
        f (((γ : GL (Fin 2) ℝ) 1 1)⁻¹ * x * (γ : GL (Fin 2) ℝ) 0 0) := by
  let r := ((γ : GL (Fin 2) ℝ) 1 1)⁻¹ * (γ : GL (Fin 2) ℝ) 0 0
  have hr : r ≠ 0 := mul_ne_zero (inv_ne_zero (diag_entries_ne_zero γ).2)
    (diag_entries_ne_zero γ).1
  change ⇑(diagPrefactor s γ • scaleMeasureHCLE s.re hr f) =ᵐ[measureH s.re] _
  filter_upwards [Lp.coeFn_smul (diagPrefactor s γ) (scaleMeasureHCLE s.re hr f),
    coeFn_scaleMeasureHCLE s.re hr f] with x hx1 hx2
  rw [hx1, Pi.smul_apply, hx2, smul_eq_mul]
  unfold diagPrefactor
  have harg : r * x = ((γ : GL (Fin 2) ℝ) 1 1)⁻¹ * x * (γ : GL (Fin 2) ℝ) 0 0 := by
    dsimp only [r]; ring
  rw [harg]

private lemma norm_diagRepCLM (s : ℂ) (γ : diagonalSubgroup) (f : weightedL2H s.re) :
    ‖diagRepCLM s γ f‖ = ‖f‖ := by
  let r := ((γ : GL (Fin 2) ℝ) 1 1)⁻¹ * (γ : GL (Fin 2) ℝ) 0 0
  have hr : r ≠ 0 := mul_ne_zero (inv_ne_zero (diag_entries_ne_zero γ).2)
    (diag_entries_ne_zero γ).1
  have hr_pos : 0 < |r| := abs_pos.mpr hr
  change ‖diagPrefactor s γ • scaleMeasureHCLE s.re hr f‖ = ‖f‖
  rw [norm_smul, norm_diagPrefactor, norm_scaleMeasureHCLE s.re hr f, ← mul_assoc,
    ← Real.rpow_add hr_pos]
  have hexp : (1 - s.re) / 2 + (s.re - 1) / 2 = 0 := by ring
  rw [hexp, Real.rpow_zero, one_mul]

/-- The representation $R$ of the diagonal subgroup $D \le \mathrm{GL}(2, \mathbb{R})$ on
$H_{\mathrm{Re}(s)} = L^2(\mathbb{R}, |x|^{-\mathrm{Re}(s)}\,dx)$ sending $\gamma(a, d)$ to the
operator $f(x) \mapsto |a|^{(1 - s)/2} |d|^{(s - 1)/2} f(d^{-1} x a)$. -/
def diagRep (s : ℂ) : ContRepresentation ℂ diagonalSubgroup (weightedL2H s.re) where
  toMonoidHom :=
    { toFun := diagRepCLM s
      map_one' := by
        ext f : 1
        apply Lp.ext
        filter_upwards [coeFn_diagRepCLM_measureH s 1 f] with x hx
        have h00 : (((1 : diagonalSubgroup) : GL (Fin 2) ℝ) 0 0) = 1 := rfl
        have h11 : (((1 : diagonalSubgroup) : GL (Fin 2) ℝ) 1 1) = 1 := rfl
        rw [hx, h00, h11]
        simp
      map_mul' γ₁ γ₂ := by
        ext f : 1
        apply Lp.ext
        let r₁ := ((γ₁ : GL (Fin 2) ℝ) 1 1)⁻¹ * (γ₁ : GL (Fin 2) ℝ) 0 0
        have hr₁ : r₁ ≠ 0 := mul_ne_zero (inv_ne_zero (diag_entries_ne_zero γ₁).2)
          (diag_entries_ne_zero γ₁).1
        have hq₁ : QuasiMeasurePreserving (r₁ • · : ℝ → ℝ) (measureH s.re) (measureH s.re) :=
          QuasiMeasurePreserving.of_map_le_smul (measurable_const_smul r₁)
            (map_smul_measureH_le s.re hr₁)
        obtain ⟨hm00, hm11⟩ := diag_mul_entries γ₁ γ₂
        filter_upwards [coeFn_diagRepCLM_measureH s (γ₁ * γ₂) f,
          coeFn_diagRepCLM_measureH s γ₁ (diagRepCLM s γ₂ f),
          hq₁.ae_eq_comp (coeFn_diagRepCLM_measureH s γ₂ f)] with x hx12 hx1 hx2
        simp only [Function.comp_apply, smul_eq_mul] at hx2
        have hr₁x : r₁ * x = ((γ₁ : GL (Fin 2) ℝ) 1 1)⁻¹ * x * (γ₁ : GL (Fin 2) ℝ) 0 0 := by
          dsimp only [r₁]; ring
        rw [hr₁x] at hx2
        change (diagRepCLM s (γ₁ * γ₂) f : ℝ → ℂ) x =
          (diagRepCLM s γ₁ (diagRepCLM s γ₂ f) : ℝ → ℂ) x
        rw [hx12, hx1, hx2, hm00, hm11]
        have harg : ((γ₂ : GL (Fin 2) ℝ) 1 1)⁻¹ *
            (((γ₁ : GL (Fin 2) ℝ) 1 1)⁻¹ * x * (γ₁ : GL (Fin 2) ℝ) 0 0) *
            (γ₂ : GL (Fin 2) ℝ) 0 0 =
            ((γ₁ : GL (Fin 2) ℝ) 1 1 * (γ₂ : GL (Fin 2) ℝ) 1 1)⁻¹ * x *
              ((γ₁ : GL (Fin 2) ℝ) 0 0 * (γ₂ : GL (Fin 2) ℝ) 0 0) := by
          rw [mul_inv]; ring
        rw [harg, abs_mul, abs_mul]
        push_cast
        rw [Complex.mul_cpow_ofReal_nonneg (abs_nonneg _) (abs_nonneg _),
          Complex.mul_cpow_ofReal_nonneg (abs_nonneg _) (abs_nonneg _)]
        ring }

/-- Almost-everywhere formula with respect to `measureH s.re` for the action of $\gamma \in D$
under `diagRep s`. -/
theorem coeFn_diagRep_apply_measureH (s : ℂ) (γ : diagonalSubgroup) (f : weightedL2H s.re) :
    ⇑(diagRep s γ f) =ᵐ[measureH s.re] fun x : ℝ ↦
      (((|(γ : GL (Fin 2) ℝ) 0 0| : ℝ) : ℂ) ^ ((1 - s) / 2)) *
        (((|(γ : GL (Fin 2) ℝ) 1 1| : ℝ) : ℂ) ^ ((s - 1) / 2)) *
        f (((γ : GL (Fin 2) ℝ) 1 1)⁻¹ * x * (γ : GL (Fin 2) ℝ) 0 0) :=
  coeFn_diagRepCLM_measureH s γ f

/-- Lebesgue almost-everywhere formula for the action of $\gamma \in D$ under `diagRep s`. -/
theorem coeFn_diagRep_apply (s : ℂ) (γ : diagonalSubgroup) (f : weightedL2H s.re) :
    ⇑(diagRep s γ f) =ᵐ[volume] fun x : ℝ ↦
      (((|(γ : GL (Fin 2) ℝ) 0 0| : ℝ) : ℂ) ^ ((1 - s) / 2)) *
        (((|(γ : GL (Fin 2) ℝ) 1 1| : ℝ) : ℂ) ^ ((s - 1) / 2)) *
        f (((γ : GL (Fin 2) ℝ) 1 1)⁻¹ * x * (γ : GL (Fin 2) ℝ) 0 0) :=
  ae_eq_measureH_iff.mp (coeFn_diagRep_apply_measureH s γ f)

/-- Pointwise Lebesgue almost-everywhere evaluation of $R(\gamma(a, d)) f$ on $H_{\mathrm{Re}(s)}$:
$$(R(\gamma(a, d)) f)(x) = |a|^{(1 - s)/2} |d|^{(s - 1)/2} f(d^{-1} x a).$$ -/
theorem coeFn_diagRep_gammaMatrix (s : ℂ) (a d : ℝˣ) (f : weightedL2H s.re) :
    ⇑(diagRep s ⟨gammaMatrix a d, gammaMatrix_mem_diagonalSubgroup a d⟩ f) =ᵐ[volume]
      fun x : ℝ ↦ (((|(a : ℝ)| : ℝ) : ℂ) ^ ((1 - s) / 2)) *
        (((|(d : ℝ)| : ℝ) : ℂ) ^ ((s - 1) / 2)) *
        f ((d : ℝ)⁻¹ * x * (a : ℝ)) :=
  by simpa using coeFn_diagRep_apply s ⟨gammaMatrix a d, gammaMatrix_mem_diagonalSubgroup a d⟩ f

/-- Pointwise `measureH s.re` almost-everywhere evaluation of $R(\gamma(a, d)) f$. -/
theorem coeFn_diagRep_gammaMatrix_measureH (s : ℂ) (a d : ℝˣ) (f : weightedL2H s.re) :
    ⇑(diagRep s ⟨gammaMatrix a d, gammaMatrix_mem_diagonalSubgroup a d⟩ f) =ᵐ[measureH s.re]
      fun x : ℝ ↦ (((|(a : ℝ)| : ℝ) : ℂ) ^ ((1 - s) / 2)) *
        (((|(d : ℝ)| : ℝ) : ℂ) ^ ((s - 1) / 2)) *
        f ((d : ℝ)⁻¹ * x * (a : ℝ)) :=
  by simpa using
    coeFn_diagRep_apply_measureH s ⟨gammaMatrix a d, gammaMatrix_mem_diagonalSubgroup a d⟩ f

/-- The diagonal representation $R$ on $H_{\mathrm{Re}(s)}$ is unitary for every $s \in \mathbb{C}$.
-/
theorem isUnitary_diagRep (s : ℂ) : (diagRep s).IsUnitary :=
  (ContRepresentation.isUnitary_iff_norm_map _).mpr (norm_diagRepCLM s)

/-- Every operator $R(\gamma)$ commutes with the parity reflection $f(x) \mapsto f(-x)$ on
$H_{\mathrm{Re}(s)}$. -/
theorem diagRep_parityFlip (s : ℂ) (γ : diagonalSubgroup) (f : weightedL2H s.re) :
    diagRep s γ (parityFlip s.re f) = parityFlip s.re (diagRep s γ f) := by
  apply Lp.ext
  rw [ae_eq_measureH_iff]
  let r := ((γ : GL (Fin 2) ℝ) 1 1)⁻¹ * (γ : GL (Fin 2) ℝ) 0 0
  have hr : r ≠ 0 := mul_ne_zero (inv_ne_zero (diag_entries_ne_zero γ).2)
    (diag_entries_ne_zero γ).1
  have hqr := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hr
  have hqn := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
  filter_upwards [coeFn_diagRep_apply s γ (parityFlip s.re f),
    hqr.ae_eq_comp (coeFn_parityFlip s.re f),
    coeFn_parityFlip s.re (diagRep s γ f),
    hqn.ae_eq_comp (coeFn_diagRep_apply s γ f)] with x hx1 hx2 hx3 hx4
  simp only [Function.comp_apply, smul_eq_mul] at hx2 hx4
  have hr_arg : r * x = ((γ : GL (Fin 2) ℝ) 1 1)⁻¹ * x * (γ : GL (Fin 2) ℝ) 0 0 := by
    dsimp only [r]; ring
  rw [hr_arg] at hx2
  rw [hx1, hx2, hx3, hx4]
  congr 1
  congr 1
  ring

/-- The closed subspace $H_{\mathrm{Re}(s)}^+$ of even functions is invariant under $R(\gamma)$. -/
theorem diagRep_mem_evenSubspace (s : ℂ) (γ : diagonalSubgroup) {f : weightedL2H s.re}
    (hf : f ∈ evenSubspace s.re) :
    diagRep s γ f ∈ evenSubspace s.re := by
  rw [mem_evenSubspace_iff] at hf ⊢
  rw [← diagRep_parityFlip, hf]

/-- The closed subspace $H_{\mathrm{Re}(s)}^-$ of odd functions is invariant under $R(\gamma)$. -/
theorem diagRep_mem_oddSubspace (s : ℂ) (γ : diagonalSubgroup) {f : weightedL2H s.re}
    (hf : f ∈ oddSubspace s.re) :
    diagRep s γ f ∈ oddSubspace s.re := by
  rw [mem_oddSubspace_iff] at hf ⊢
  rw [← diagRep_parityFlip, hf, map_neg]

/-- The subrepresentation of $R$ on the closed even subspace $H_{\mathrm{Re}(s)}^+$. -/
def diagRepEven (s : ℂ) : ContRepresentation ℂ diagonalSubgroup (evenSubspace s.re) :=
  (diagRep s).subrepresentation (evenSubspace s.re) fun γ _ hf ↦ diagRep_mem_evenSubspace s γ hf

/-- The subrepresentation of $R$ on the closed odd subspace $H_{\mathrm{Re}(s)}^-$. -/
def diagRepOdd (s : ℂ) : ContRepresentation ℂ diagonalSubgroup (oddSubspace s.re) :=
  (diagRep s).subrepresentation (oddSubspace s.re) fun γ _ hf ↦ diagRep_mem_oddSubspace s γ hf

@[simp, grind =]
theorem coe_diagRepEven_apply (s : ℂ) (γ : diagonalSubgroup) (v : evenSubspace s.re) :
    ((diagRepEven s γ v : evenSubspace s.re) : weightedL2H s.re) = diagRep s γ v :=
  ContRepresentation.coe_subrepresentation_apply γ v

@[simp, grind =]
theorem coe_diagRepOdd_apply (s : ℂ) (γ : diagonalSubgroup) (v : oddSubspace s.re) :
    ((diagRepOdd s γ v : oddSubspace s.re) : weightedL2H s.re) = diagRep s γ v :=
  ContRepresentation.coe_subrepresentation_apply γ v

/-- The restricted representation `diagRepEven s` on $H_{\mathrm{Re}(s)}^+$ is unitary. -/
theorem isUnitary_diagRepEven (s : ℂ) : (diagRepEven s).IsUnitary :=
  (isUnitary_diagRep s).subrepresentation _

/-- The restricted representation `diagRepOdd s` on $H_{\mathrm{Re}(s)}^-$ is unitary. -/
theorem isUnitary_diagRepOdd (s : ℂ) : (diagRepOdd s).IsUnitary :=
  (isUnitary_diagRep s).subrepresentation _

/-! ### 2. Laplace Uniqueness on $(0, \infty)$ and Even Gaussian Orthogonality -/

private lemma eq_zero_of_continuousAt_Ioi_of_ae_zero {Φ : ℝ → ℂ}
    (hcont : ∀ t > 0, ContinuousAt Φ t)
    (hae : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), Φ t = 0) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    Φ t₀ = 0 := by
  by_contra hne
  have hmem : {t : ℝ | Φ t ≠ 0} ∈ 𝓝 t₀ :=
    (hcont t₀ ht₀).preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hne)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hmem
  let r := min δ t₀
  have hr : 0 < r := lt_min hδ ht₀
  have hsub : Ioo t₀ (t₀ + r) ⊆ {t : ℝ | t ∈ Ioi (0 : ℝ) ∧ Φ t ≠ 0} := by
    intro t ⟨ht1, ht2⟩
    refine ⟨ht₀.trans ht1, hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht1)]
    linarith [min_le_left δ t₀]
  have hzero : volume {t : ℝ | t ∈ Ioi (0 : ℝ) ∧ Φ t ≠ 0} = 0 := by
    rw [ae_restrict_iff' measurableSet_Ioi, ae_iff] at hae
    simpa [not_imp] using hae
  have hvol_zero : volume (Ioo t₀ (t₀ + r)) = 0 := measure_mono_null hsub hzero
  rw [Real.volume_Ioo, add_sub_cancel_left] at hvol_zero
  exact (ENNReal.ofReal_pos.mpr hr).ne' hvol_zero

private lemma ae_eq_zero_real_of_forall_nat_laplace {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioi 0) volume)
    (hzero : ∀ n : ℕ, ∫ u in Ioi (0 : ℝ), g u * Real.exp (-(n : ℝ) * u) = 0) :
    g =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0 := by
  let ν₀ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let g₀ : ℝ → ℝ := hg.aestronglyMeasurable.mk g
  have hg₀_meas : Measurable g₀ := hg.aestronglyMeasurable.measurable_mk
  have hg₀_ae : g =ᵐ[ν₀] g₀ := hg.aestronglyMeasurable.ae_eq_mk
  have hg₀_int : Integrable g₀ ν₀ := hg.congr hg₀_ae
  let gp : ℝ → ℝ := fun u ↦ max (g₀ u) 0
  let gm : ℝ → ℝ := fun u ↦ max (-g₀ u) 0
  have hgp_meas : Measurable gp := hg₀_meas.max measurable_const
  have hgm_meas : Measurable gm := hg₀_meas.neg.max measurable_const
  have hgp_nn : ∀ u, 0 ≤ gp u := fun _ ↦ le_max_right _ _
  have hgm_nn : ∀ u, 0 ≤ gm u := fun _ ↦ le_max_right _ _
  have hgp_int : Integrable gp ν₀ := by
    refine hg₀_int.norm.mono' hgp_meas.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_of_nonneg (hgp_nn u), Real.norm_eq_abs]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have hgm_int : Integrable gm ν₀ := by
    refine hg₀_int.norm.mono' hgm_meas.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_of_nonneg (hgm_nn u), Real.norm_eq_abs]
    exact max_le (neg_le_abs _) (abs_nonneg _)
  let μp : Measure ℝ := ν₀.withDensity fun u ↦ ENNReal.ofReal (gp u)
  let μm : Measure ℝ := ν₀.withDensity fun u ↦ ENNReal.ofReal (gm u)
  let _ : IsFiniteMeasure μp := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hgp_int (ae_of_all _ hgp_nn)]
    exact ENNReal.ofReal_lt_top
  let _ : IsFiniteMeasure μm := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hgm_int (ae_of_all _ hgm_nn)]
    exact ENNReal.ofReal_lt_top
  let τp : Measure ℝ≥0 := μp.map Real.toNNReal
  let τm : Measure ℝ≥0 := μm.map Real.toNNReal
  have heval : ∀ (w : ℝ → ℝ) (hw_meas : Measurable w) (hw_nn : ∀ u, 0 ≤ w u) (n : ℕ),
      (∫ x : ℝ≥0, Real.exp (-(n : ℝ) * (x : ℝ))
        ∂((ν₀.withDensity fun u ↦ ENNReal.ofReal (w u)).map Real.toNNReal)) =
      ∫ u, w u * Real.exp (-(n : ℝ) * u) ∂ν₀ := by
    intro w hw_meas hw_nn n
    let μw := ν₀.withDensity fun u ↦ ENNReal.ofReal (w u)
    have hmeas_exp : AEStronglyMeasurable (fun x : ℝ≥0 ↦ Real.exp (-(n : ℝ) * (x : ℝ)))
        (μw.map Real.toNNReal) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).aestronglyMeasurable
    rw [integral_map measurable_real_toNNReal.aemeasurable hmeas_exp,
      integral_withDensity_eq_integral_toReal_smul hw_meas.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    rw [ENNReal.toReal_ofReal (hw_nn u), Real.coe_toNNReal u hu.le, smul_eq_mul]
  have hτ_eq : τp = τm := by
    refine TauCeti.Measure.ext_of_forall_integral_exp_neg_natCast_mul_eq fun n ↦ ?_
    rw [heval gp hgp_meas hgp_nn n, heval gm hgm_meas hgm_nn n, ← sub_eq_zero,
      ← integral_sub]
    · have hdiff : (fun u : ℝ ↦ gp u * Real.exp (-(n : ℝ) * u) -
          gm u * Real.exp (-(n : ℝ) * u)) =ᵐ[ν₀]
          fun u : ℝ ↦ g u * Real.exp (-(n : ℝ) * u) := by
        filter_upwards [hg₀_ae] with u hu
        dsimp only [gp, gm]
        rw [hu, ← sub_mul]
        congr 1
        rcases le_total (g₀ u) 0 with hle | hge
        · rw [max_eq_right hle, max_eq_left (neg_nonneg.mpr hle)]; ring
        · rw [max_eq_left hge, max_eq_right (neg_nonpos.mpr hge)]; ring
      rw [integral_congr_ae hdiff]
      exact hzero n
    · refine hgp_int.mono' (hgp_meas.mul (by fun_prop)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      rw [Real.norm_of_nonneg (mul_nonneg (hgp_nn u) (Real.exp_nonneg _))]
      exact mul_le_of_le_one_right (hgp_nn u) (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) hu.le))
    · refine hgm_int.mono' (hgm_meas.mul (by fun_prop)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      rw [Real.norm_of_nonneg (mul_nonneg (hgm_nn u) (Real.exp_nonneg _))]
      exact mul_le_of_le_one_right (hgm_nn u) (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) hu.le))
  have hμ_eq_on_Ioi : ∀ E : Set ℝ, MeasurableSet E → E ⊆ Ioi 0 → μp E = μm E := by
    intro E hE hE_sub
    have hpre : Real.toNNReal ⁻¹' ((Subtype.val : ℝ≥0 → ℝ) ⁻¹' E) = E := by
      ext u
      simp only [mem_preimage]
      constructor
      · intro hu
        change (Real.toNNReal u : ℝ) ∈ E at hu
        have hpos : 0 < (Real.toNNReal u : ℝ) := hE_sub hu
        have hu_pos : 0 < u := by
          by_contra hle; push Not at hle
          rw [Real.toNNReal_of_nonpos hle, NNReal.coe_zero] at hpos
          exact lt_irrefl 0 hpos
        rwa [Real.coe_toNNReal u hu_pos.le] at hu
      · intro hu
        change (Real.toNNReal u : ℝ) ∈ E
        rw [Real.coe_toNNReal u (hE_sub hu).le]
        exact hu
    have hmeas_sub : MeasurableSet ((Subtype.val : ℝ≥0 → ℝ) ⁻¹' E) :=
      continuous_subtype_val.measurable hE
    have hmap_eq := congrArg (fun ρ : Measure ℝ≥0 ↦ ρ ((Subtype.val : ℝ≥0 → ℝ) ⁻¹' E)) hτ_eq
    dsimp only [τp, τm] at hmap_eq
    rw [Measure.map_apply measurable_real_toNNReal (by exact hmeas_sub),
      Measure.map_apply measurable_real_toNNReal (by exact hmeas_sub), hpre] at hmap_eq
    exact hmap_eq
  let Ep : Set ℝ := {u : ℝ | 0 < u ∧ 0 < g₀ u}
  let Em : Set ℝ := {u : ℝ | 0 < u ∧ g₀ u < 0}
  have hEp_meas : MeasurableSet Ep :=
    measurableSet_Ioi.inter (measurableSet_lt measurable_const hg₀_meas)
  have hEm_meas : MeasurableSet Em :=
    measurableSet_Ioi.inter (measurableSet_lt hg₀_meas measurable_const)
  have hmeas_gp : Measurable fun u : ℝ ↦ ENNReal.ofReal (gp u) := by fun_prop
  have hmeas_gm : Measurable fun u : ℝ ↦ ENNReal.ofReal (gm u) := by fun_prop
  have hμm_Ep : μm Ep = 0 := by
    rw [withDensity_apply _ hEp_meas, lintegral_eq_zero_iff hmeas_gm]
    filter_upwards [ae_restrict_mem hEp_meas] with u ⟨_, hu⟩
    simp [gm, max_eq_right (neg_nonpos.mpr hu.le)]
  have hEp_null : ν₀ Ep = 0 := by
    have h0 : μp Ep = 0 := (hμ_eq_on_Ioi Ep hEp_meas fun _ hu ↦ hu.1).trans hμm_Ep
    rw [withDensity_apply _ hEp_meas, lintegral_eq_zero_iff hmeas_gp] at h0
    have hae_not : ∀ᵐ u ∂ν₀, u ∉ Ep := by
      filter_upwards [ae_imp_of_ae_restrict h0] with u hu huEp
      have hpos : 0 < gp u := lt_of_lt_of_le huEp.2 (le_max_left _ _)
      exact (ENNReal.ofReal_pos.mpr hpos).ne' (hu huEp)
    rw [ae_iff] at hae_not; simpa using hae_not
  have hμp_Em : μp Em = 0 := by
    rw [withDensity_apply _ hEm_meas, lintegral_eq_zero_iff hmeas_gp]
    filter_upwards [ae_restrict_mem hEm_meas] with u ⟨_, hu⟩
    simp [gp, max_eq_right hu.le]
  have hEm_null : ν₀ Em = 0 := by
    have h0 : μm Em = 0 := (hμ_eq_on_Ioi Em hEm_meas fun _ hu ↦ hu.1).symm.trans hμp_Em
    rw [withDensity_apply _ hEm_meas, lintegral_eq_zero_iff hmeas_gm] at h0
    have hae_not : ∀ᵐ u ∂ν₀, u ∉ Em := by
      filter_upwards [ae_imp_of_ae_restrict h0] with u hu huEm
      have hpos : 0 < gm u := lt_of_lt_of_le (neg_pos.mpr huEm.2) (le_max_left _ _)
      exact (ENNReal.ofReal_pos.mpr hpos).ne' (hu huEm)
    rw [ae_iff] at hae_not; simpa using hae_not
  have hg₀_zero : g₀ =ᵐ[ν₀] 0 := by
    have h1 : ∀ᵐ u ∂ν₀, u ∉ Ep := by rw [ae_iff]; simpa using hEp_null
    have h2 : ∀ᵐ u ∂ν₀, u ∉ Em := by rw [ae_iff]; simpa using hEm_null
    filter_upwards [ae_restrict_mem measurableSet_Ioi, h1, h2] with u hu hnotp hnotm
    rcases lt_trichotomy (g₀ u) 0 with hlt | heq | hgt
    · exact absurd ⟨hu, hlt⟩ hnotm
    · exact heq
    · exact absurd ⟨hu, hgt⟩ hnotp
  exact hg₀_ae.trans hg₀_zero

/-- **Laplace transform uniqueness on $(0, \infty)$**: if $h : \mathbb{R} \to \mathbb{C}$ has
$u \mapsto h(u) e^{-t u}$ integrable on $(0, \infty)$ for every $t > 0$ and its Laplace transform
vanishes for Lebesgue almost every $t > 0$, then $h = 0$ almost everywhere on $(0, \infty)$. -/
theorem ae_eq_zero_of_laplace_eq_zero_Ioi {h : ℝ → ℂ}
    (hh_int : ∀ t > 0, IntegrableOn (fun u : ℝ ↦ h u * (Real.exp (-t * u) : ℂ)) (Ioi 0) volume)
    (hh_zero : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      ∫ u in Ioi (0 : ℝ), h u * (Real.exp (-t * u) : ℂ) = 0) :
    h =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0 := by
  let ν₀ := volume.restrict (Ioi (0 : ℝ))
  let Φ : ℝ → ℂ := fun t ↦ ∫ u, h u * (Real.exp (-t * u) : ℂ) ∂ν₀
  have hΦ_cont : ∀ t₀ > 0, ContinuousAt Φ t₀ := by
    intro t₀ ht₀
    have ht_half : 0 < t₀ / 2 := half_pos ht₀
    have hdom : Integrable (fun u : ℝ ↦ ‖h u * (Real.exp (-(t₀ / 2) * u) : ℂ)‖) ν₀ :=
      (hh_int (t₀ / 2) ht_half).norm
    have hmeas_h : AEStronglyMeasurable h ν₀ := by
      refine ((hh_int 1 one_pos).aestronglyMeasurable.mul
        (Measurable.aestronglyMeasurable (by fun_prop : Measurable fun u : ℝ ↦
          (Real.exp u : ℂ)))).congr ?_
      filter_upwards with u
      rw [Pi.mul_apply, mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
      simp
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u : ℝ ↦ ‖h u * (Real.exp (-(t₀ / 2) * u) : ℂ)‖) ?_ ?_ hdom ?_
    · exact Eventually.of_forall fun t ↦
        hmeas_h.mul (Measurable.aestronglyMeasurable (by fun_prop))
    · filter_upwards [Ioi_mem_nhds (by linarith : t₀ / 2 < t₀)] with t (ht : t₀ / 2 < t)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith)) (norm_nonneg _)
    · filter_upwards with u
      exact (Continuous.tendsto (by fun_prop :
        Continuous fun t : ℝ ↦ h u * (Real.exp (-t * u) : ℂ)) t₀)
  have hΦ_all : ∀ t > 0, Φ t = 0 := fun t ht ↦
    eq_zero_of_continuousAt_Ioi_of_ae_zero hΦ_cont hh_zero ht
  let h₁ : ℝ → ℂ := fun u ↦ h u * (Real.exp (-u) : ℂ)
  have hh₁_int : Integrable h₁ ν₀ := by
    have h1 : Integrable (fun u : ℝ ↦ h u * (Real.exp (-1 * u) : ℂ)) ν₀ := hh_int 1 one_pos
    simpa [h₁, neg_one_mul] using h1
  have hre_zero : (fun u : ℝ ↦ (h₁ u).re) =ᵐ[ν₀] 0 := by
    refine ae_eq_zero_real_of_forall_nat_laplace
      (Complex.reCLM.integrable_comp hh₁_int) fun n ↦ ?_
    have hcomm := Complex.reCLM.integral_comp_comm
      (hh_int (1 + (n : ℝ)) (by positivity))
    have heq : (fun u : ℝ ↦ (h₁ u).re * Real.exp (-(n : ℝ) * u)) =
        fun u : ℝ ↦ Complex.reCLM (h u * (Real.exp (-(1 + (n : ℝ)) * u) : ℂ)) := by
      ext u; dsimp only [h₁, Complex.reCLM_apply]
      have hre_h1 : (h u * (Real.exp (-u) : ℂ)).re = (h u).re * Real.exp (-u) := by
        rw [mul_comm, Complex.re_ofReal_mul]; ring
      rw [hre_h1, mul_comm (h u), Complex.re_ofReal_mul]
      have hexp : Real.exp (-(1 + (n : ℝ)) * u) = Real.exp (-u) * Real.exp (-(n : ℝ) * u) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]; ring
    rw [show (∫ u in Ioi (0 : ℝ), (h₁ u).re * Real.exp (-(n : ℝ) * u)) =
        ∫ u, (h₁ u).re * Real.exp (-(n : ℝ) * u) ∂ν₀ from rfl, heq, hcomm]
    exact congrArg Complex.re (hΦ_all (1 + (n : ℝ)) (by positivity))
  have him_zero : (fun u : ℝ ↦ (h₁ u).im) =ᵐ[ν₀] 0 := by
    refine ae_eq_zero_real_of_forall_nat_laplace
      (Complex.imCLM.integrable_comp hh₁_int) fun n ↦ ?_
    have hcomm := Complex.imCLM.integral_comp_comm
      (hh_int (1 + (n : ℝ)) (by positivity))
    have heq : (fun u : ℝ ↦ (h₁ u).im * Real.exp (-(n : ℝ) * u)) =
        fun u : ℝ ↦ Complex.imCLM (h u * (Real.exp (-(1 + (n : ℝ)) * u) : ℂ)) := by
      ext u; dsimp only [h₁, Complex.imCLM_apply]
      have him_h1 : (h u * (Real.exp (-u) : ℂ)).im = (h u).im * Real.exp (-u) := by
        rw [mul_comm, Complex.im_ofReal_mul]; ring
      rw [him_h1, mul_comm (h u), Complex.im_ofReal_mul]
      have hexp : Real.exp (-(1 + (n : ℝ)) * u) = Real.exp (-u) * Real.exp (-(n : ℝ) * u) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]; ring
    rw [show (∫ u in Ioi (0 : ℝ), (h₁ u).im * Real.exp (-(n : ℝ) * u)) =
        ∫ u, (h₁ u).im * Real.exp (-(n : ℝ) * u) ∂ν₀ from rfl, heq, hcomm]
    exact congrArg Complex.im (hΦ_all (1 + (n : ℝ)) (by positivity))
  filter_upwards [hre_zero, him_zero] with u hre him
  have hh₁_u : h₁ u = 0 := Complex.ext hre him
  dsimp only [h₁] at hh₁_u
  exact (mul_eq_zero.mp hh₁_u).resolve_right
    (Complex.ofReal_ne_zero.mpr (Real.exp_pos (-u)).ne')

/-- Convenience form of Laplace uniqueness on $(0, \infty)$ for $h \in L^1(0, \infty)$. -/
theorem ae_eq_zero_of_integrableOn_of_laplace_eq_zero_Ioi {h : ℝ → ℂ}
    (hh : IntegrableOn h (Ioi 0) volume)
    (hh_zero : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      ∫ u in Ioi (0 : ℝ), h u * (Real.exp (-t * u) : ℂ) = 0) :
    h =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0 := by
  refine ae_eq_zero_of_laplace_eq_zero_Ioi (fun t ht ↦ ?_) hh_zero
  refine hh.norm.mono' (hh.aestronglyMeasurable.mul
    (Measurable.aestronglyMeasurable (by fun_prop))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) hu.le))

/-- **Even Gaussian orthogonality lemma**: if an almost everywhere even function
$w : \mathbb{R} \to \mathbb{C}$ is integrable against $\exp(-x^2 / (4 \xi))$ for every $\xi > 0$
and $\int_{\mathbb{R}} w(x) \exp(-x^2 / (4 \xi))\,dx = 0$ for almost every $\xi > 0$, then
$w = 0$ Lebesgue almost everywhere on $\mathbb{R}$. -/
theorem ae_eq_zero_of_even_gaussian_integral_eq_zero {w : ℝ → ℂ}
    (hw_even : ∀ᵐ x : ℝ, w (-x) = w x)
    (hw_int : ∀ ξ > 0, Integrable (fun x : ℝ ↦ w x * (Real.exp (-x ^ 2 / (4 * ξ)) : ℂ)) volume)
    (hw_zero : ∀ᵐ ξ ∂volume.restrict (Ioi (0 : ℝ)),
      ∫ x : ℝ, w x * (Real.exp (-x ^ 2 / (4 * ξ)) : ℂ) = 0) :
    w =ᵐ[volume] 0 := by
  let Ψ : ℝ → ℂ := fun ξ ↦ ∫ x : ℝ, w x * (Real.exp (-x ^ 2 / (4 * ξ)) : ℂ)
  have hmeas_w : AEStronglyMeasurable w volume := by
    refine ((hw_int 1 one_pos).aestronglyMeasurable.mul
      (Measurable.aestronglyMeasurable (by fun_prop : Measurable fun x : ℝ ↦
        (Real.exp (x ^ 2 / 4) : ℂ)))).congr ?_
    filter_upwards with x
    rw [Pi.mul_apply, mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    have hexp : -x ^ 2 / (4 * 1) + x ^ 2 / 4 = 0 := by ring
    rw [hexp]
    simp
  have hΨ_cont : ∀ ξ₀ > 0, ContinuousAt Ψ ξ₀ := by
    intro ξ₀ hξ₀
    have h2ξ₀ : 0 < 2 * ξ₀ := by positivity
    have hdom : Integrable (fun x : ℝ ↦
        ‖w x * (Real.exp (-x ^ 2 / (4 * (2 * ξ₀))) : ℂ)‖) volume :=
      (hw_int (2 * ξ₀) h2ξ₀).norm
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x : ℝ ↦ ‖w x * (Real.exp (-x ^ 2 / (4 * (2 * ξ₀))) : ℂ)‖) ?_ ?_ hdom ?_
    · exact Eventually.of_forall fun ξ ↦
        hmeas_w.mul (Measurable.aestronglyMeasurable (by fun_prop))
    · filter_upwards [Ioo_mem_nhds (by linarith : ξ₀ / 2 < ξ₀) (by linarith : ξ₀ < 2 * ξ₀)]
        with ξ ⟨hξ1, hξ2⟩
      filter_upwards with x
      have hξ_pos : 0 < ξ := (half_pos hξ₀).trans hξ1
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg x) (by positivity) (by linarith)
    · filter_upwards with x
      have hcont_at : ContinuousAt (fun ξ : ℝ ↦ w x * (Real.exp (-x ^ 2 / (4 * ξ)) : ℂ)) ξ₀ := by
        refine continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp
          (Real.continuous_exp.continuousAt.comp ?_))
        exact continuousAt_const.div (continuousAt_const.mul continuousAt_id) (by positivity)
      exact hcont_at.tendsto
  have hΨ_all : ∀ ξ > 0, Ψ ξ = 0 := fun ξ hξ ↦
    eq_zero_of_continuousAt_Ioi_of_ae_zero hΨ_cont hw_zero hξ
  have hIoi_zero : ∀ ξ > 0,
      ∫ x in Ioi (0 : ℝ), w x * (Real.exp (-x ^ 2 / (4 * ξ)) : ℂ) = 0 := by
    intro ξ hξ
    let g : ℝ → ℂ := fun x ↦ w x * (Real.exp (-x ^ 2 / (4 * ξ)) : ℂ)
    have hg_int : Integrable g volume := hw_int ξ hξ
    have hsplit : ∫ x : ℝ, g x = (∫ x in Iic (0 : ℝ), g x) + ∫ x in Ioi (0 : ℝ), g x := by
      rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hg_int.integrableOn hg_int.integrableOn, Iic_union_Ioi, Measure.restrict_univ]
    have hneg_eq : ∫ x in Iic (0 : ℝ), g x = ∫ x in Ioi (0 : ℝ), g x := by
      rw [← neg_zero, ← integral_comp_neg_Iic 0 g, neg_zero]
      refine integral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [hw_even] with x hx
      dsimp only [g]
      rw [hx, neg_sq]
    have htot : (2 : ℂ) * ∫ x in Ioi (0 : ℝ), g x = 0 := by
      have h0 : ∫ x : ℝ, g x = 0 := hΨ_all ξ hξ
      rw [hsplit, hneg_eq, ← two_mul] at h0
      exact h0
    exact (mul_eq_zero.mp htot).resolve_left two_ne_zero
  let h : ℝ → ℂ := fun u ↦ ((2⁻¹ * u ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * w (Real.sqrt u)
  have hsub_pt : ∀ (t : ℝ) {x : ℝ}, 0 < x →
      (2 * x ^ ((2 : ℝ) - 1)) • (h (x ^ (2 : ℝ)) * (Real.exp (-t * x ^ (2 : ℝ)) : ℂ)) =
        w x * (Real.exp (-t * x ^ 2) : ℂ) := by
    intro t x hx
    have hx_sq : x ^ (2 : ℝ) = x ^ 2 := Real.rpow_ofNat x 2
    have hpow : (x ^ 2) ^ (-(1 / 2 : ℝ)) = x⁻¹ := by
      rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx.le]
      norm_num [Real.rpow_neg_one]
    have hmul1 : (2 : ℝ) * x ^ ((2 : ℝ) - 1) * (2⁻¹ * (x ^ 2) ^ (-(1 / 2 : ℝ))) = 1 := by
      norm_num
      rw [hpow]
      field_simp [hx.ne']
    rw [hx_sq]
    dsimp only [h]
    rw [Real.sqrt_sq hx.le, Complex.real_smul, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul,
      hmul1, Complex.ofReal_one, one_mul]
  have hh_int : ∀ t > 0,
      IntegrableOn (fun u : ℝ ↦ h u * (Real.exp (-t * u) : ℂ)) (Ioi 0) volume := by
    intro t ht
    let ξ := (4 * t)⁻¹
    have hξ : 0 < ξ := by positivity
    rw [← integrableOn_Ioi_comp_rpow_iff _ (p := 2) two_ne_zero]
    refine ((hw_int ξ hξ).integrableOn).congr_fun (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
    rw [abs_of_pos two_pos]
    have hexp : -x ^ 2 / (4 * ξ) = -t * x ^ 2 := by
      dsimp only [ξ]; field_simp [ht.ne']
    dsimp only
    rw [hexp]
    exact (hsub_pt t hx).symm
  have hh_lap : ∀ t > 0, ∫ u in Ioi (0 : ℝ), h u * (Real.exp (-t * u) : ℂ) = 0 := by
    intro t ht
    let ξ := (4 * t)⁻¹
    have hξ : 0 < ξ := by positivity
    rw [← integral_comp_rpow_Ioi_of_pos (g := fun u : ℝ ↦ h u * (Real.exp (-t * u) : ℂ)) two_pos]
    have hcongr : ∫ x in Ioi (0 : ℝ),
        (2 * x ^ ((2 : ℝ) - 1)) • (h (x ^ (2 : ℝ)) * (Real.exp (-t * x ^ (2 : ℝ)) : ℂ)) =
        ∫ x in Ioi (0 : ℝ), w x * (Real.exp (-x ^ 2 / (4 * ξ)) : ℂ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
      rw [hsub_pt t hx]
      congr 2
      dsimp only [ξ]; field_simp [ht.ne']
    rw [hcongr]
    exact hIoi_zero ξ hξ
  have hh_ae : h =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0 :=
    ae_eq_zero_of_laplace_eq_zero_Ioi hh_int <| by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact hh_lap t ht
  have hint_norm_x : IntegrableOn (fun x : ℝ ↦ ‖w x‖ * Real.exp (-x ^ 2)) (Ioi 0) volume := by
    refine ((hw_int (4⁻¹ : ℝ) (by positivity)).norm.integrableOn).congr_fun (fun x _ ↦ ?_)
      measurableSet_Ioi
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    congr 2; ring
  have hint_zero : ∫ x in Ioi (0 : ℝ), ‖w x‖ * Real.exp (-x ^ 2) = 0 := by
    have hnorm_sub : ∀ x ∈ Ioi (0 : ℝ),
        (2 * x ^ ((2 : ℝ) - 1)) • (‖h (x ^ (2 : ℝ))‖ * Real.exp (-x ^ (2 : ℝ))) =
          ‖w x‖ * Real.exp (-x ^ 2) := by
      intro x (hx : 0 < x)
      have hpt := congrArg (‖·‖) (hsub_pt 1 hx)
      simpa only [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * x ^ ((2 : ℝ) - 1)),
        smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
        neg_one_mul] using hpt
    rw [← setIntegral_congr_fun measurableSet_Ioi hnorm_sub,
      integral_comp_rpow_Ioi_of_pos (g := fun u : ℝ ↦ ‖h u‖ * Real.exp (-u)) two_pos]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hh_ae] with u hu
    simp [hu]
  have hw_Ioi : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), w x = 0 := by
    have hae_nn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun x : ℝ ↦ ‖w x‖ * Real.exp (-x ^ 2) :=
      ae_of_all _ fun x ↦ mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae hae_nn hint_norm_x).mp hint_zero
    filter_upwards [hae0] with x hx
    exact norm_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right (Real.exp_pos _).ne')
  have hw_Iio : ∀ᵐ x ∂volume.restrict (Iio (0 : ℝ)), w x = 0 := by
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Ioi 0 = Iio 0 := by ext x; simp
    have hrestrict : QuasiMeasurePreserving (Neg.neg : ℝ → ℝ)
        (volume.restrict (Iio (0 : ℝ))) (volume.restrict (Ioi (0 : ℝ))) := by
      rw [← hpre]
      exact ((Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
        measurableSet_Ioi).quasiMeasurePreserving
    filter_upwards [ae_restrict_of_ae hw_even, hrestrict.ae_eq_comp hw_Ioi] with x hwe hneg
    rw [← hwe]
    exact hneg
  have hnot_pos : ∀ᵐ x : ℝ, 0 < x → w x = 0 := ae_imp_of_ae_restrict hw_Ioi
  have hnot_neg : ∀ᵐ x : ℝ, x < 0 → w x = 0 := ae_imp_of_ae_restrict hw_Iio
  have hne0 : ∀ᵐ x : ℝ, x ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hnot_pos, hnot_neg, hne0] with x hpos hneg hx0
  rcases lt_or_gt_of_ne hx0 with hlt | hgt
  · exact hneg hlt
  · exact hpos hgt


end Papers.arxiv_1901_06004

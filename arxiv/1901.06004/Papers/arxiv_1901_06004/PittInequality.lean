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

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Function.Lp.Precomposition
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Weighted Space $H_s$, Angular Fourier Transform, and Pitt's $L^2$ Inequality

This file constructs the weighted Hilbert space $H_\sigma = L^2(\mathbb{R}, |x|^{-\sigma}\,dx)$
with its orthogonal decomposition into even and odd closed subspaces $H_\sigma^+ \oplus H_\sigma^-$,
defines the angular-frequency Fourier transform
$(\mathcal{F}f)(x) = \int_{-\infty}^\infty e^{-ixy} f(y)\,dy$ on
$L^1(\mathbb{R}) \cap L^2(\mathbb{R})$ and its continuous linear equivalence extension on
$L^2(\mathbb{R})$, proves its intertwining relation $\mathcal{F} T(a) = T(a^{-1}) \mathcal{F}$
with the unitary dilation group $T(a)$ of $\mathbb{R}^\times$, and establishes Pitt's weighted
$L^2$ Fourier inequality for $0 < s < 1$ unconditionally under standard Lean axioms via the
Gamma--Gaussian--Schur method.

## Main declarations

* `Papers.arxiv_1901_06004.measureH`, `Papers.arxiv_1901_06004.weightedL2H`: the power-weighted
  Radon measure $|x|^{-\sigma}\,dx$ on $\mathbb{R}$ and Hilbert space
  $H_\sigma = L^2(\mathbb{R}, |x|^{-\sigma}\,dx)$.
* `Papers.arxiv_1901_06004.parityFlip`, `Papers.arxiv_1901_06004.evenSubspace`,
  `Papers.arxiv_1901_06004.oddSubspace`: the unitary reflection $f(x) \mapsto f(-x)$ on $H_\sigma$
  and the closed orthogonal subspaces $H_\sigma^+$ and $H_\sigma^-$ satisfying
  $H_\sigma^+ \sqcap H_\sigma^- = \bot$ and $H_\sigma^+ \sqcup H_\sigma^- = \top$.
* `Papers.arxiv_1901_06004.angularFourierIntegral`,
  `Papers.arxiv_1901_06004.angularFourierEquiv`: the angular Fourier integral
  $\int_{\mathbb{R}} e^{-ixy} f(y)\,dy$ and its continuous linear equivalence on $L^2(\mathbb{R})$.
* `Papers.arxiv_1901_06004.dilationOp`,
  `Papers.arxiv_1901_06004.angularFourierEquiv_dilationOp`: the unitary dilation operator
  $(T(a)f)(x) = |a|^{1/2} f(ax)$ for $a \in \mathbb{R}^\times$ and $\mathcal{F} T(a) = T(a^{-1})
  \mathcal{F}$.
* `Papers.arxiv_1901_06004.pitt_lintegral_inequality`,
  `Papers.arxiv_1901_06004.pitt_fourier_inequality_of_lp`,
  `Papers.arxiv_1901_06004.pitt_fourier_inequality_of_mem_weightedL2H`,
  `Papers.arxiv_1901_06004.pitt_angularFourierIntegral_inequality`: Pitt's weighted $L^2$
  inequality $\int_{\mathbb{R}} |\hat{f}(x)|^2 |x|^{-s}\,dx \le C \int_{\mathbb{R}} |f(x)|^2
  |x|^s\,dx$ for $0 < s < 1$.

## Source correspondence

* `main.tex`, Section 1 (line 65) and Section 5 (lines 269, 275, 301, 356, 381--385):
  $H_s = L^2(\mathbb{R}, |x|^{-s}\,dx)$ and $H_s = H_s^+ \oplus H_s^-$.
* `main.tex`, Section 4: Theorem 4.1 (Eq. (4.1)), angular Fourier normalization (lines 169, 267),
  and unitary dilation intertwining Eq. (4.3) (lines 198--204).

## Formalization notes

* Section 4 (line 166) momentarily writes $H_s = L^2(\mathbb{R}, |x|^s\,dx)$, whereas Section 1
  (line 65), Lemma 4.2 (line 191), and Section 5 (lines 275, 301, 381) consistently use
  $|x|^{-s}\,dx$; `measureH` and `weightedL2H` follow $|x|^{-s}\,dx$.
* Theorem 4.1 (Eq. (4.1), line 172) prints $|\hat{f}(x)|^2 |x|^s$ on the right-hand side instead
  of $|f(x)|^2 |x|^s$ (applied immediately on line 191), and line 199 writes $a^{1/2} f(ax)$
  instead of $|a|^{1/2} f(ax)$ for $a \in \mathbb{R}^\times$. Both repaired forms are formalized
  here; see `README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal FourierTransform InnerProductSpace Real Topology

namespace Papers.arxiv_1901_06004

/-! ### 1. Weighted Hilbert space $H_\sigma$ and mutual absolute continuity -/

/-- The power-weighted Radon measure $|x|^{-\sigma}\,dx$ on $\mathbb{R}$ underlying the Hilbert
space $H_\sigma = L^2(\mathbb{R}, |x|^{-\sigma}\,dx)$. -/
def measureH (σ : ℝ) : Measure ℝ :=
  volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (|x| ^ (-σ))

theorem measureH_def (σ : ℝ) :
    measureH σ = volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (|x| ^ (-σ)) := by rfl

/-- The weighted Hilbert space $H_\sigma = L^2(\mathbb{R}, |x|^{-\sigma}\,dx)$ of complex-valued
functions square-integrable against $|x|^{-\sigma}\,dx$. -/
abbrev weightedL2H (σ : ℝ) : Type :=
  Lp ℂ 2 (measureH σ)

private lemma measurable_densityH (σ : ℝ) :
    Measurable fun x : ℝ ↦ ENNReal.ofReal (|x| ^ (-σ)) := by fun_prop

private lemma ae_volume_ne_zero : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by rw [ae_iff]; simp

instance instSigmaFiniteMeasureH (σ : ℝ) : SigmaFinite (measureH σ) := by
  rw [measureH_def]; infer_instance

/-- The weighted measure $|x|^{-\sigma}\,dx$ is absolutely continuous with respect to Lebesgue
measure on $\mathbb{R}$. -/
theorem measureH_absolutelyContinuous (σ : ℝ) : measureH σ ≪ volume :=
  withDensity_absolutelyContinuous volume _

/-- Lebesgue measure on $\mathbb{R}$ is absolutely continuous with respect to $|x|^{-\sigma}\,dx$,
since $|x|^{-\sigma} > 0$ outside $\{0\}$ and $\{0\}$ has Lebesgue measure zero. -/
theorem volume_absolutelyContinuous_measureH (σ : ℝ) : volume ≪ measureH σ := by
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_
  rw [measureH_def, withDensity_apply _ hs, lintegral_eq_zero_iff (measurable_densityH σ)] at h0
  have hs_ae : ∀ᵐ x : ℝ ∂volume, x ∉ s := by
    filter_upwards [ae_imp_of_ae_restrict h0, ae_volume_ne_zero] with x hx hx0 hxs
    exact absurd (hx hxs)
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (abs_pos.mpr hx0) (-σ))).ne'
  rw [ae_iff] at hs_ae; simpa using hs_ae

@[simp, grind =]
theorem measureH_eq_zero_iff (σ : ℝ) {s : Set ℝ} : measureH σ s = 0 ↔ volume s = 0 :=
  ⟨fun h ↦ volume_absolutelyContinuous_measureH σ h,
    fun h ↦ measureH_absolutelyContinuous σ h⟩

@[simp, grind =]
theorem ae_measureH_iff {σ : ℝ} {P : ℝ → Prop} :
    (∀ᵐ x ∂measureH σ, P x) ↔ ∀ᵐ x ∂volume, P x := by
  simp only [ae_iff, measureH_eq_zero_iff]

theorem ae_eq_measureH_iff {σ : ℝ} {α : Type*} {f g : ℝ → α} :
    f =ᵐ[measureH σ] g ↔ f =ᵐ[volume] g := ae_measureH_iff

theorem aestronglyMeasurable_measureH_iff {σ : ℝ} {E : Type*} [TopologicalSpace E] {f : ℝ → E} :
    AEStronglyMeasurable f (measureH σ) ↔ AEStronglyMeasurable f volume :=
  ⟨fun h ↦ h.mono_ac (volume_absolutelyContinuous_measureH σ),
    fun h ↦ h.mono_ac (measureH_absolutelyContinuous σ)⟩

theorem lintegral_measureH (σ : ℝ) {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f volume) :
    ∫⁻ x, f x ∂measureH σ = ∫⁻ x, ENNReal.ofReal (|x| ^ (-σ)) * f x := by
  rw [measureH_def, lintegral_withDensity_eq_lintegral_mul₀ (measurable_densityH σ).aemeasurable hf]
  rfl

theorem integrable_measureH_iff (σ : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} :
    Integrable f (measureH σ) ↔ Integrable (fun x : ℝ ↦ (|x| ^ (-σ)) • f x) volume := by
  rw [measureH_def, integrable_withDensity_iff_integrable_smul₀'
    (measurable_densityH σ).aemeasurable (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integrable_congr (ae_of_all _ fun x ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (abs_nonneg x) (-σ))])

theorem integral_measureH (σ : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    ∫ x, f x ∂measureH σ = ∫ x, (|x| ^ (-σ)) • f x := by
  rw [measureH_def, integral_withDensity_eq_integral_toReal_smul (measurable_densityH σ)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (abs_nonneg x) (-σ))])

/-- Membership in $L^2(\mathbb{R}, |x|^{-\sigma}\,dx)$ is equivalent to Lebesgue almost everywhere
strong measurability together with Lebesgue integrability of $x \mapsto \|f(x)\|^2 |x|^{-\sigma}$.
-/
theorem memLp_two_measureH_iff (σ : ℝ) {f : ℝ → ℂ} :
    MemLp f 2 (measureH σ) ↔
      AEStronglyMeasurable f volume ∧ Integrable (fun x : ℝ ↦ ‖f x‖ ^ 2 * |x| ^ (-σ)) volume := by
  constructor
  · intro hf
    have hsq := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
    rw [integrable_measureH_iff] at hsq
    exact ⟨aestronglyMeasurable_measureH_iff.mp hf.aestronglyMeasurable,
      hsq.congr (ae_of_all _ fun x ↦ by simp [mul_comm])⟩
  · rintro ⟨hmeas, hint⟩
    rw [memLp_two_iff_integrable_sq_norm (aestronglyMeasurable_measureH_iff.mpr hmeas),
      integrable_measureH_iff]
    exact hint.congr (ae_of_all _ fun x ↦ by simp [mul_comm])

theorem integrable_norm_sq_mul_rpow_of_weightedL2H (σ : ℝ) (f : weightedL2H σ) :
    Integrable (fun x : ℝ ↦ ‖f x‖ ^ 2 * |x| ^ (-σ)) volume :=
  ((memLp_two_measureH_iff σ).mp (Lp.memLp f)).2

/-- The squared norm of $f \in H_\sigma$ equals $\int_{\mathbb{R}} \|f(x)\|^2 |x|^{-\sigma}\,dx$. -/
theorem norm_sq_weightedL2H_eq_integral (σ : ℝ) (f : weightedL2H σ) :
    ‖f‖ ^ 2 = ∫ x : ℝ, ‖f x‖ ^ 2 * |x| ^ (-σ) := by
  have hre : ‖f‖ ^ 2 = Complex.reCLM (inner ℂ f f) := by
    rw [Complex.reCLM_apply, inner_self_eq_norm_sq_to_K]; norm_cast
  rw [hre, L2.inner_def, ← Complex.reCLM.integral_comp_comm (L2.integrable_inner f f)]
  have hpt : (fun x : ℝ ↦ Complex.reCLM (inner ℂ (f x) (f x))) = fun x : ℝ ↦ ‖f x‖ ^ 2 := by
    ext x; rw [Complex.reCLM_apply, inner_self_eq_norm_sq_to_K]; norm_cast
  rw [hpt, integral_measureH]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [smul_eq_mul, mul_comm])

theorem integrable_inner_mul_rpow_of_weightedL2H (σ : ℝ) (f g : weightedL2H σ) :
    Integrable (fun x : ℝ ↦ inner ℂ (f x) (g x) * ((|x| ^ (-σ) : ℝ) : ℂ)) volume := by
  have hint : Integrable (fun x : ℝ ↦ inner ℂ (f x) (g x)) (measureH σ) := L2.integrable_inner f g
  rw [integrable_measureH_iff] at hint
  exact hint.congr (ae_of_all _ fun x ↦ by simp [Complex.real_smul, mul_comm])

/-- The inner product on $H_\sigma$ is given by integrating $\langle f(x), g(x) \rangle_{\mathbb{C}}
|x|^{-\sigma}$ against Lebesgue measure. -/
theorem inner_weightedL2H_eq_integral (σ : ℝ) (f g : weightedL2H σ) :
    inner ℂ f g = ∫ x : ℝ, inner ℂ (f x) (g x) * ((|x| ^ (-σ) : ℝ) : ℂ) := by
  rw [L2.inner_def, integral_measureH]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; simp [Complex.real_smul, mul_comm])

/-! ### 2. Unitary parity reflection and even/odd orthogonal decomposition -/

private lemma map_neg_measureH (σ : ℝ) :
    (measureH σ).map (Neg.neg : ℝ → ℝ) = measureH σ := by
  ext s hs
  rw [Measure.map_apply measurable_neg hs, measureH_def, withDensity_apply _ hs,
    withDensity_apply _ (measurable_neg hs),
    ← (Measure.measurePreserving_neg volume).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding]
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' ((Neg.neg : ℝ → ℝ) ⁻¹' s) = s := by
    ext x; simp
  rw [hpre]
  simp [abs_neg]

private lemma map_neg_measureH_le (σ : ℝ) :
    (measureH σ).map (Neg.neg : ℝ → ℝ) ≤ (1 : ℝ≥0∞) • measureH σ := by
  rw [map_neg_measureH, one_smul]

private def parityFlipCLE (σ : ℝ) : weightedL2H σ ≃L[ℂ] weightedL2H σ :=
  Lp.compEquivOfMapLeSmul ℂ measurable_neg ENNReal.one_ne_top (map_neg_measureH_le σ)
    measurable_neg ENNReal.one_ne_top (map_neg_measureH_le σ) neg_neg neg_neg

private lemma coeFn_parityFlipCLE (σ : ℝ) (f : weightedL2H σ) :
    ⇑(parityFlipCLE σ f) =ᵐ[measureH σ] fun x : ℝ ↦ f (-x) := by
  rw [parityFlipCLE, Lp.compEquivOfMapLeSmul_apply]
  exact Lp.coeFn_compOfMapLeSmul measurable_neg ENNReal.one_ne_top (map_neg_measureH_le σ) f

/-- The unitary reflection involution $f(x) \mapsto f(-x)$ on $H_\sigma$. -/
def parityFlip (σ : ℝ) : weightedL2H σ ≃ₗᵢ[ℂ] weightedL2H σ :=
  { (parityFlipCLE σ).toLinearEquiv with
    norm_map' := fun f ↦ by
      simp only [ContinuousLinearEquiv.coe_toLinearEquiv]
      have hemp : MeasurableEmbedding (Neg.neg : ℝ → ℝ) :=
        (MeasurableEquiv.neg ℝ).measurableEmbedding
      rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (coeFn_parityFlipCLE σ f),
        ← Function.comp_def, ← hemp.eLpNorm_map_measure, map_neg_measureH] }

theorem coeFn_parityFlip_measureH (σ : ℝ) (f : weightedL2H σ) :
    ⇑(parityFlip σ f) =ᵐ[measureH σ] fun x : ℝ ↦ f (-x) := coeFn_parityFlipCLE σ f

theorem coeFn_parityFlip (σ : ℝ) (f : weightedL2H σ) :
    ⇑(parityFlip σ f) =ᵐ[volume] fun x : ℝ ↦ f (-x) :=
  ae_eq_measureH_iff.mp (coeFn_parityFlip_measureH σ f)

@[simp, grind =]
theorem parityFlip_apply_apply (σ : ℝ) (f : weightedL2H σ) :
    parityFlip σ (parityFlip σ f) = f := by
  apply Lp.ext
  have hq : QuasiMeasurePreserving (Neg.neg : ℝ → ℝ) (measureH σ) (measureH σ) :=
    ⟨measurable_neg.aemeasurable, by rw [map_neg_measureH]⟩
  filter_upwards [coeFn_parityFlip_measureH σ (parityFlip σ f),
    hq.ae_eq_comp (coeFn_parityFlip_measureH σ f)] with x hx1 hx2
  simp only [Function.comp_apply] at hx2; rw [hx1, hx2, neg_neg]

@[simp, grind =]
theorem parityFlip_symm (σ : ℝ) : (parityFlip σ).symm = parityFlip σ :=
  LinearIsometryEquiv.ext fun f ↦ (parityFlip σ).injective (by simp)

theorem inner_parityFlip_left (σ : ℝ) (f g : weightedL2H σ) :
    inner ℂ (parityFlip σ f) g = inner ℂ f (parityFlip σ g) := by
  conv_lhs => rw [← parityFlip_apply_apply σ g]
  exact (parityFlip σ).inner_map_map f (parityFlip σ g)

/-- The closed subspace $H_\sigma^+ \subseteq H_\sigma$ of almost everywhere even functions. -/
def evenSubspace (σ : ℝ) : Submodule ℂ (weightedL2H σ) :=
  LinearMap.ker ((parityFlip σ).toLinearMap - LinearMap.id)

/-- The closed subspace $H_\sigma^- \subseteq H_\sigma$ of almost everywhere odd functions. -/
def oddSubspace (σ : ℝ) : Submodule ℂ (weightedL2H σ) :=
  LinearMap.ker ((parityFlip σ).toLinearMap + LinearMap.id)

theorem evenSubspace_def (σ : ℝ) :
    evenSubspace σ = LinearMap.ker ((parityFlip σ).toLinearMap - LinearMap.id) := by rfl

theorem oddSubspace_def (σ : ℝ) :
    oddSubspace σ = LinearMap.ker ((parityFlip σ).toLinearMap + LinearMap.id) := by rfl

@[simp, grind =]
theorem mem_evenSubspace_iff (σ : ℝ) (f : weightedL2H σ) :
    f ∈ evenSubspace σ ↔ parityFlip σ f = f := by
  rw [evenSubspace_def, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  rfl

theorem mem_evenSubspace_iff_ae (σ : ℝ) (f : weightedL2H σ) :
    f ∈ evenSubspace σ ↔ ∀ᵐ x : ℝ, f (-x) = f x := by
  rw [mem_evenSubspace_iff, Lp.ext_iff, ae_eq_measureH_iff]
  exact ⟨fun h ↦ EventuallyEq.trans (coeFn_parityFlip σ f).symm h,
    fun h ↦ EventuallyEq.trans (coeFn_parityFlip σ f) h⟩

@[simp, grind =]
theorem mem_oddSubspace_iff (σ : ℝ) (f : weightedL2H σ) :
    f ∈ oddSubspace σ ↔ parityFlip σ f = -f := by
  rw [oddSubspace_def, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply,
    add_eq_zero_iff_eq_neg]
  rfl

theorem mem_oddSubspace_iff_ae (σ : ℝ) (f : weightedL2H σ) :
    f ∈ oddSubspace σ ↔ ∀ᵐ x : ℝ, f (-x) = -f x := by
  rw [mem_oddSubspace_iff, Lp.ext_iff, ae_eq_measureH_iff]
  have hneg : ⇑(-f) =ᵐ[volume] fun x : ℝ ↦ -f x := ae_eq_measureH_iff.mp (Lp.coeFn_neg f)
  exact ⟨fun h ↦ EventuallyEq.trans (coeFn_parityFlip σ f).symm (EventuallyEq.trans h hneg),
    fun h ↦ EventuallyEq.trans (coeFn_parityFlip σ f) (EventuallyEq.trans h hneg.symm)⟩

theorem isClosed_evenSubspace (σ : ℝ) : IsClosed (evenSubspace σ : Set (weightedL2H σ)) := by
  have heq : (evenSubspace σ : Set (weightedL2H σ)) = {f | parityFlip σ f = f} := by
    ext f; exact mem_evenSubspace_iff σ f
  rw [heq]; exact isClosed_eq (parityFlip σ).continuous continuous_id

instance instCompleteSpaceEvenSubspace (σ : ℝ) : CompleteSpace (evenSubspace σ) :=
  (isClosed_evenSubspace σ).completeSpace_coe

theorem isClosed_oddSubspace (σ : ℝ) : IsClosed (oddSubspace σ : Set (weightedL2H σ)) := by
  have heq : (oddSubspace σ : Set (weightedL2H σ)) = {f | parityFlip σ f = -f} := by
    ext f; exact mem_oddSubspace_iff σ f
  rw [heq]; exact isClosed_eq (parityFlip σ).continuous continuous_neg

instance instCompleteSpaceOddSubspace (σ : ℝ) : CompleteSpace (oddSubspace σ) :=
  (isClosed_oddSubspace σ).completeSpace_coe

/-- Every even element of $H_\sigma$ is orthogonal to every odd element of $H_\sigma$. -/
theorem inner_eq_zero_of_mem_even_of_mem_odd {σ : ℝ} {f g : weightedL2H σ}
    (hf : f ∈ evenSubspace σ) (hg : g ∈ oddSubspace σ) :
    inner ℂ f g = 0 := by
  refine CharZero.eq_neg_self_iff.mp ?_
  calc
    inner ℂ f g = inner ℂ (parityFlip σ f) (parityFlip σ g) :=
      ((parityFlip σ).inner_map_map f g).symm
    _ = inner ℂ f (-g) := by rw [(mem_evenSubspace_iff σ f).mp hf, (mem_oddSubspace_iff σ g).mp hg]
    _ = -inner ℂ f g := inner_neg_right f g

theorem inner_eq_zero_of_mem_odd_of_mem_even {σ : ℝ} {f g : weightedL2H σ}
    (hf : f ∈ oddSubspace σ) (hg : g ∈ evenSubspace σ) :
    inner ℂ f g = 0 := by
  rw [← inner_conj_symm, inner_eq_zero_of_mem_even_of_mem_odd hg hf, map_zero]

@[simp, grind =]
theorem evenSubspace_inf_oddSubspace (σ : ℝ) :
    evenSubspace σ ⊓ oddSubspace σ = ⊥ := by
  rw [eq_bot_iff]
  exact fun f hf ↦ inner_self_eq_zero.mp (inner_eq_zero_of_mem_even_of_mem_odd hf.1 hf.2)

private lemma mem_evenSubspace_proj (σ : ℝ) (f : weightedL2H σ) :
    (2 : ℂ)⁻¹ • (f + parityFlip σ f) ∈ evenSubspace σ := by
  rw [mem_evenSubspace_iff]; simp only [map_smul, map_add, parityFlip_apply_apply, add_comm]

private lemma mem_oddSubspace_proj (σ : ℝ) (f : weightedL2H σ) :
    (2 : ℂ)⁻¹ • (f - parityFlip σ f) ∈ oddSubspace σ := by
  rw [mem_oddSubspace_iff]
  simp only [map_smul, map_sub, parityFlip_apply_apply, ← smul_neg, neg_sub]

private lemma add_even_odd_proj (σ : ℝ) (f : weightedL2H σ) :
    (2 : ℂ)⁻¹ • (f + parityFlip σ f) + (2 : ℂ)⁻¹ • (f - parityFlip σ f) = f := by
  simp only [← smul_add, add_add_sub_cancel, ← two_smul ℂ f, smul_smul]; norm_num

@[simp, grind =]
theorem evenSubspace_sup_oddSubspace (σ : ℝ) :
    evenSubspace σ ⊔ oddSubspace σ = ⊤ := by
  rw [eq_top_iff]; intro f _
  rw [← add_even_odd_proj σ f]
  exact Submodule.add_mem_sup (mem_evenSubspace_proj σ f) (mem_oddSubspace_proj σ f)

theorem isCompl_evenSubspace_oddSubspace (σ : ℝ) :
    IsCompl (evenSubspace σ) (oddSubspace σ) :=
  IsCompl.of_eq (evenSubspace_inf_oddSubspace σ) (evenSubspace_sup_oddSubspace σ)

@[simp, grind =]
theorem evenSubspace_orthogonal (σ : ℝ) : (evenSubspace σ)ᗮ = oddSubspace σ := by
  ext g; rw [Submodule.mem_orthogonal]
  refine ⟨fun hg ↦ ?_, fun hg f hf ↦ inner_eq_zero_of_mem_even_of_mem_odd hf hg⟩
  set ge := (2 : ℂ)⁻¹ • (g + parityFlip σ g)
  set go := (2 : ℂ)⁻¹ • (g - parityFlip σ g)
  have hge : ge ∈ evenSubspace σ := mem_evenSubspace_proj σ g
  have hgo : go ∈ oddSubspace σ := mem_oddSubspace_proj σ g
  have hsum : ge + go = g := add_even_odd_proj σ g
  have h0 : inner ℂ ge (ge + go) = 0 := by rw [hsum]; exact hg ge hge
  rw [inner_add_right, inner_eq_zero_of_mem_even_of_mem_odd hge hgo, add_zero,
    inner_self_eq_zero] at h0
  rwa [← hsum, h0, zero_add]

@[simp, grind =]
theorem oddSubspace_orthogonal (σ : ℝ) : (oddSubspace σ)ᗮ = evenSubspace σ := by
  rw [← evenSubspace_orthogonal, Submodule.orthogonal_orthogonal]

/-! ### 3. Angular Fourier transform $\mathcal{F}$ and unitary dilation intertwining -/

/-- The angular-frequency Fourier integral $(\mathcal{F}f)(x) = \int_{\mathbb{R}} e^{-ixy}
f(y)\,dy$. -/
def angularFourierIntegral (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ y : ℝ, Complex.exp (-Complex.I * x * y) * f y

theorem angularFourierIntegral_def (f : ℝ → ℂ) (x : ℝ) :
    angularFourierIntegral f x = ∫ y : ℝ, Complex.exp (-Complex.I * x * y) * f y := by rfl

/-- The angular Fourier integral agrees with the standard unitary-frequency Fourier integral
evaluated at $x / (2\pi)$. -/
theorem angularFourierIntegral_eq_fourier (f : ℝ → ℂ) (x : ℝ) :
    angularFourierIntegral f x = 𝓕 f (x / (2 * Real.pi)) := by
  rw [angularFourierIntegral_def, Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only; rw [smul_eq_mul]; congr 1; congr 1
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  push_cast; field_simp [hpi]

theorem continuous_angularFourierIntegral {f : ℝ → ℂ} (hf : Integrable f volume) :
    Continuous (angularFourierIntegral f) := by
  rw [funext (angularFourierIntegral_eq_fourier f)]
  exact hf.continuous_fourier.comp (continuous_id.div_const (2 * Real.pi))

theorem norm_angularFourierIntegral_le (f : ℝ → ℂ) (x : ℝ) :
    ‖angularFourierIntegral f x‖ ≤ ∫ y : ℝ, ‖f y‖ := by
  rw [angularFourierIntegral_def]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq <| integral_congr_ae <|
    ae_of_all _ fun y ↦ ?_)
  dsimp only
  have hexp : (-Complex.I * (x : ℂ) * (y : ℂ)) = (-(x * y) : ℝ) * Complex.I := by push_cast; ring
  rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma map_smul_real_le {c : ℝ} (hc : c ≠ 0) :
    (volume : Measure ℝ).map (c • ·) ≤
      ENNReal.ofReal |(c ^ Module.finrank ℝ ℝ)⁻¹| • (volume : Measure ℝ) :=
  (Measure.map_addHaar_smul (volume : Measure ℝ) hc).le

private def freqScaleEquiv :
    Lp ℂ 2 (volume : Measure ℝ) ≃L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Lp.compEquivOfMapLeSmul ℂ
    (measurable_const_smul (2 * Real.pi)⁻¹) ENNReal.ofReal_ne_top
    (map_smul_real_le (inv_ne_zero Real.two_pi_pos.ne'))
    (measurable_const_smul (2 * Real.pi)) ENNReal.ofReal_ne_top
    (map_smul_real_le Real.two_pi_pos.ne')
    (fun x ↦ smul_inv_smul₀ Real.two_pi_pos.ne' x)
    (fun x ↦ inv_smul_smul₀ Real.two_pi_pos.ne' x)

private lemma coeFn_freqScaleEquiv (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ⇑(freqScaleEquiv g) =ᵐ[volume] fun x : ℝ ↦ g (x / (2 * Real.pi)) := by
  rw [freqScaleEquiv, Lp.compEquivOfMapLeSmul_apply]
  filter_upwards [Lp.coeFn_compOfMapLeSmul (𝕜 := ℂ)
    (measurable_const_smul (2 * Real.pi)⁻¹) ENNReal.ofReal_ne_top
    (map_smul_real_le (inv_ne_zero Real.two_pi_pos.ne')) g] with x hx
  simpa [Function.comp_apply, div_eq_inv_mul] using hx

private lemma coeFn_freqScaleEquiv_symm (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ⇑(freqScaleEquiv.symm g) =ᵐ[volume] fun x : ℝ ↦ g (2 * Real.pi * x) := by
  rw [freqScaleEquiv, Lp.compEquivOfMapLeSmul_symm_apply]
  filter_upwards [Lp.coeFn_compOfMapLeSmul (𝕜 := ℂ) (measurable_const_smul (2 * Real.pi))
    ENNReal.ofReal_ne_top (map_smul_real_le Real.two_pi_pos.ne') g] with x hx
  simpa [Function.comp_apply] using hx

/-- The continuous linear equivalence $\mathcal{F}$ on $L^2(\mathbb{R})$ extending the angular
Fourier integral $(\mathcal{F}f)(x) = \int_{\mathbb{R}} e^{-ixy} f(y)\,dy$. -/
def angularFourierEquiv : Lp ℂ 2 (volume : Measure ℝ) ≃L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  (Lp.fourierTransformₗᵢ ℝ ℂ).toContinuousLinearEquiv.trans freqScaleEquiv

theorem coeFn_angularFourierEquiv_eq_fourier (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ⇑(angularFourierEquiv f) =ᵐ[volume]
      fun x : ℝ ↦ (𝓕 f : Lp ℂ 2 (volume : Measure ℝ)) (x / (2 * Real.pi)) :=
  coeFn_freqScaleEquiv (𝓕 f)

/-- On $L^1(\mathbb{R}) \cap L^2(\mathbb{R})$, the $L^2$ angular Fourier transform
`angularFourierEquiv` agrees almost everywhere with `angularFourierIntegral`. -/
theorem coeFn_angularFourierEquiv_of_integrable {f : ℝ → ℂ}
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    ⇑(angularFourierEquiv (hf₂.toLp f)) =ᵐ[volume] angularFourierIntegral f := by
  have hq := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ)
    (inv_ne_zero Real.two_pi_pos.ne')
  filter_upwards [coeFn_angularFourierEquiv_eq_fourier (hf₂.toLp f),
    hq.ae_eq_comp (hf₁.coeFn_fourier_toLp hf₂)] with x hx1 hx2
  simp only [Function.comp_apply, smul_eq_mul, ← div_eq_inv_mul] at hx2
  rw [hx1, hx2, ← angularFourierIntegral_eq_fourier]

private def lpNegCLM : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Lp.compOfMapLeSmul ℂ measurable_neg ENNReal.one_ne_top (by rw [Measure.map_neg_eq_self, one_smul])

private lemma coeFn_lpNegCLM (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ⇑(lpNegCLM f) =ᵐ[volume] fun x : ℝ ↦ f (-x) :=
  Lp.coeFn_compOfMapLeSmul measurable_neg ENNReal.one_ne_top
    (by rw [Measure.map_neg_eq_self, one_smul]) f

private lemma fourierInv_lp_eq_lpNeg_fourier (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (𝓕⁻ f : Lp ℂ 2 (volume : Measure ℝ)) = lpNegCLM (𝓕 f) := by
  refine DenseRange.induction_on (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) f
    (isClosed_eq (FourierTransform.fourierInvCLM ℂ (Lp ℂ 2 (volume : Measure ℝ))).continuous
      (lpNegCLM.continuous.comp
        (FourierTransform.fourierCLM ℂ (Lp ℂ 2 (volume : Measure ℝ))).continuous)) fun φ ↦ ?_
  simp only [SchwartzMap.toLpCLM_apply, SchwartzMap.toLp_fourierInv_eq, SchwartzMap.toLp_fourier_eq]
  apply Lp.ext
  have hq := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
  filter_upwards [(𝓕⁻ φ).coeFn_toLp 2 volume, coeFn_lpNegCLM ((𝓕 φ).toLp 2),
    hq.ae_eq_comp ((𝓕 φ).coeFn_toLp 2 volume)] with x hx1 hx2 hx3
  simp only [Function.comp_apply] at hx3; rw [hx1, hx2, hx3]
  exact (congrFun (SchwartzMap.fourierInv_coe φ) x).trans
    ((Real.fourierInv_eq_fourier_neg (φ : ℝ → ℂ) x).trans
      (congrFun (SchwartzMap.fourier_coe φ) (-x)).symm)

/-- On $L^1(\mathbb{R}) \cap L^2(\mathbb{R})$, the inverse $L^2$ angular Fourier transform is
almost everywhere $(2\pi)^{-1} \int_{\mathbb{R}} e^{ixy} g(y)\,dy$. -/
theorem coeFn_angularFourierEquiv_symm_of_integrable {g : ℝ → ℂ}
    (hg₁ : Integrable g volume) (hg₂ : MemLp g 2 volume) :
    ⇑(angularFourierEquiv.symm (hg₂.toLp g)) =ᵐ[volume]
      fun x : ℝ ↦ ((2 * Real.pi : ℂ)⁻¹) * ∫ y : ℝ, Complex.exp (Complex.I * x * y) * g y := by
  let h : ℝ → ℂ := fun ξ ↦ g (2 * Real.pi * ξ)
  have hh₁ : Integrable h volume := by simpa [h] using hg₁.comp_mul_left' Real.two_pi_pos.ne'
  have hq2 := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) Real.two_pi_pos.ne'
  have hae_h : ⇑(freqScaleEquiv.symm (hg₂.toLp g)) =ᵐ[volume] h := by
    filter_upwards [coeFn_freqScaleEquiv_symm (hg₂.toLp g), hq2.ae_eq_comp hg₂.coeFn_toLp]
      with ξ h1 h2
    simp only [Function.comp_apply, smul_eq_mul] at h2; rw [h1, h2]
  have hh₂ : MemLp h 2 volume := (Lp.memLp (freqScaleEquiv.symm (hg₂.toLp g))).ae_eq hae_h
  have hsymm_eq : freqScaleEquiv.symm (hg₂.toLp g) = hh₂.toLp h :=
    Lp.ext (hae_h.trans hh₂.coeFn_toLp.symm)
  have hinv : angularFourierEquiv.symm (hg₂.toLp g) = lpNegCLM (𝓕 (hh₂.toLp h)) := by
    change (Lp.fourierTransformₗᵢ ℝ ℂ).symm (freqScaleEquiv.symm (hg₂.toLp g)) = _
    rw [hsymm_eq]; exact fourierInv_lp_eq_lpNeg_fourier (hh₂.toLp h)
  rw [hinv]
  have hq := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
  filter_upwards [coeFn_lpNegCLM (𝓕 (hh₂.toLp h)),
    hq.ae_eq_comp (hh₁.coeFn_fourier_toLp hh₂)] with x hx1 hx2
  simp only [Function.comp_apply] at hx2; rw [hx1, hx2, Real.fourier_real_eq_integral_exp_smul]
  have hcov := Measure.integral_comp_mul_left
    (fun y : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * (y : ℂ)) * g y) (2 * Real.pi)
  rw [abs_inv, abs_of_pos Real.two_pi_pos, Complex.real_smul] at hcov
  push_cast at hcov; rw [← hcov]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only [h]; rw [smul_eq_mul]; congr 1; congr 1; push_cast; ring

@[simp, grind =]
theorem norm_angularFourierEquiv (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖angularFourierEquiv f‖ = Real.sqrt (2 * Real.pi) * ‖f‖ := by
  let g : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 f
  change ‖freqScaleEquiv g‖ = Real.sqrt (2 * Real.pi) * ‖f‖
  have hnorm : ‖freqScaleEquiv g‖ = Real.sqrt (2 * Real.pi) * ‖g‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (coeFn_freqScaleEquiv g)]
    have heq : (fun x : ℝ ↦ g (x / (2 * Real.pi))) = fun x : ℝ ↦ g ((2 * Real.pi)⁻¹ • x) := by
      ext x; simp [div_eq_inv_mul]
    rw [heq, Measure.eLpNorm_comp_inv_smul volume g Real.two_pi_pos.ne' 2,
      abs_of_pos Real.two_pi_pos, Module.finrank_self, Nat.cast_one, ENNReal.toReal_ofNat,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), Real.sqrt_eq_rpow]
  rw [hnorm, Lp.norm_fourier_eq]

@[simp, grind =]
theorem norm_angularFourierEquiv_symm (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖angularFourierEquiv.symm f‖ = (Real.sqrt (2 * Real.pi))⁻¹ * ‖f‖ := by
  have h := norm_angularFourierEquiv (angularFourierEquiv.symm f)
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  have hpos : (0 : ℝ) < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr Real.two_pi_pos
  linarith [inv_mul_cancel_left₀ hpos.ne' ‖angularFourierEquiv.symm f‖,
    congrArg ((Real.sqrt (2 * Real.pi))⁻¹ * ·) h]

theorem inner_angularFourierEquiv (f g : Lp ℂ 2 (volume : Measure ℝ)) :
    inner ℂ (angularFourierEquiv f) (angularFourierEquiv g) = (2 * Real.pi : ℂ) * inner ℂ f g := by
  let S : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    { (angularFourierEquiv.toLinearEquiv.trans
        (LinearEquiv.smulOfNeZero ℂ _ ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹
          (inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.two_pi_pos).ne')))) with
      norm_map' := fun u ↦ by
        simp only [LinearEquiv.trans_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
          LinearEquiv.smulOfNeZero_apply, norm_smul, norm_inv, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr Real.two_pi_pos),
          norm_angularFourierEquiv]
        field_simp [(Real.sqrt_pos.mpr Real.two_pi_pos).ne'] }
  have hS (u : Lp ℂ 2 (volume : Measure ℝ)) :
      angularFourierEquiv u = ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) • S u := by
    simp only [S, LinearIsometryEquiv.coe_mk, LinearEquiv.trans_apply,
      ContinuousLinearEquiv.coe_toLinearEquiv, LinearEquiv.smulOfNeZero_apply, smul_smul]
    rw [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.two_pi_pos).ne'),
      one_smul]
  rw [hS f, hS g, inner_smul_left, inner_smul_right, S.inner_map_map, Complex.conj_ofReal,
    ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt Real.two_pi_pos.le]
  push_cast; rfl

private def dilationCLE (a : ℝˣ) :
    Lp ℂ 2 (volume : Measure ℝ) ≃L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Lp.compEquivOfMapLeSmul ℂ
    (measurable_const_smul (a : ℝ)) ENNReal.ofReal_ne_top (map_smul_real_le a.ne_zero)
    (measurable_const_smul (a : ℝ)⁻¹) ENNReal.ofReal_ne_top
    (map_smul_real_le (inv_ne_zero a.ne_zero))
    (fun x ↦ inv_smul_smul₀ a.ne_zero x) (fun x ↦ smul_inv_smul₀ a.ne_zero x)

private lemma coeFn_dilationCLE (a : ℝˣ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ⇑(dilationCLE a f) =ᵐ[volume] fun x : ℝ ↦ f ((a : ℝ) * x) := by
  rw [dilationCLE, Lp.compEquivOfMapLeSmul_apply]
  filter_upwards [Lp.coeFn_compOfMapLeSmul (𝕜 := ℂ)
    (measurable_const_smul (a : ℝ)) ENNReal.ofReal_ne_top (map_smul_real_le a.ne_zero) f] with x hx
  simpa [Function.comp_apply] using hx

/-- The unitary dilation operator $(T(a)f)(x) = |a|^{1/2} f(ax)$ on $L^2(\mathbb{R})$ for
$a \in \mathbb{R}^\times$. -/
def dilationOp (a : ℝˣ) :
    Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  { ((dilationCLE a).toLinearEquiv.trans
      (LinearEquiv.smulOfNeZero ℂ _ (((|(a : ℝ)| ^ (1 / 2 : ℝ) : ℝ) : ℂ))
        (Complex.ofReal_ne_zero.mpr
          (Real.rpow_pos_of_pos (abs_pos.mpr a.ne_zero) _).ne'))) with
    norm_map' := fun f ↦ by
      have hc_pos : 0 < |(a : ℝ)| ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (abs_pos.mpr a.ne_zero) _
      have hae : (dilationCLE a f : ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦ f (((a : ℝ)⁻¹)⁻¹ • x) := by
        filter_upwards [coeFn_dilationCLE a f] with x hx; simpa [inv_inv, smul_eq_mul] using hx
      have hPf : ‖dilationCLE a f‖ = |(a : ℝ)|⁻¹ ^ (1 / 2 : ℝ) * ‖f‖ := by
        rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hae,
          Measure.eLpNorm_comp_inv_smul volume f (inv_ne_zero a.ne_zero) 2,
          Module.finrank_self, Nat.cast_one, ENNReal.toReal_ofNat, abs_inv,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
      simp only [LinearEquiv.trans_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
        LinearEquiv.smulOfNeZero_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hc_pos, hPf, ← mul_assoc,
        Real.inv_rpow (abs_nonneg (a : ℝ)), mul_inv_cancel₀ hc_pos.ne', one_mul] }

theorem coeFn_dilationOp (a : ℝˣ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ⇑(dilationOp a f) =ᵐ[volume]
      fun x : ℝ ↦ (|(a : ℝ)| ^ (1 / 2 : ℝ)) • f ((a : ℝ) * x) := by
  have hdef : dilationOp a f = (((|(a : ℝ)| ^ (1 / 2 : ℝ) : ℝ) : ℂ)) • dilationCLE a f := rfl
  rw [hdef]
  filter_upwards [Lp.coeFn_smul (((|(a : ℝ)| ^ (1 / 2 : ℝ) : ℝ) : ℂ)) (dilationCLE a f),
    coeFn_dilationCLE a f] with x hx1 hx2
  rw [hx1, Pi.smul_apply, hx2]; rfl

/-- Evaluating `dilationOp 1` at `f` returns `f`. -/
@[grind =]
theorem dilationOp_one_apply (f : Lp ℂ 2 (volume : Measure ℝ)) :
    dilationOp 1 f = f := by
  apply Lp.ext; filter_upwards [coeFn_dilationOp 1 f] with x hx; simp [hx]

@[simp, grind =]
theorem dilationOp_one :
    dilationOp 1 = LinearIsometryEquiv.refl ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  LinearIsometryEquiv.ext dilationOp_one_apply

theorem dilationOp_mul_apply (a b : ℝˣ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    dilationOp (a * b) f = dilationOp a (dilationOp b f) := by
  apply Lp.ext
  have hq := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) a.ne_zero
  filter_upwards [coeFn_dilationOp (a * b) f, coeFn_dilationOp a (dilationOp b f),
    hq.ae_eq_comp (coeFn_dilationOp b f)] with x hx1 hx2 hx3
  simp only [Function.comp_apply, smul_eq_mul] at hx3
  rw [hx1, hx2, hx3]
  simp only [Units.val_mul, abs_mul, Real.mul_rpow (abs_nonneg (a : ℝ)) (abs_nonneg (b : ℝ)),
    Complex.real_smul, Complex.ofReal_mul]
  ring_nf

theorem dilationOp_mul (a b : ℝˣ) :
    dilationOp (a * b) = (dilationOp b).trans (dilationOp a) :=
  LinearIsometryEquiv.ext (dilationOp_mul_apply a b)

@[simp, grind =]
theorem dilationOp_symm (a : ℝˣ) : (dilationOp a).symm = dilationOp a⁻¹ := by
  refine LinearIsometryEquiv.ext fun f ↦ (dilationOp a).injective ?_
  rw [LinearIsometryEquiv.apply_symm_apply, ← dilationOp_mul_apply, mul_inv_cancel,
    dilationOp_one_apply]

/-- The angular Fourier transform intertwines the unitary dilation $T(a)$ with $T(a^{-1})$ on
$L^2(\mathbb{R})$: $\mathcal{F}(T(a)f) = T(a^{-1})(\mathcal{F}f)$. -/
theorem angularFourierEquiv_dilationOp (a : ℝˣ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    angularFourierEquiv (dilationOp a f) = dilationOp a⁻¹ (angularFourierEquiv f) := by
  refine DenseRange.induction_on (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) f
    (isClosed_eq
      (angularFourierEquiv.continuous.comp (dilationOp a).continuous)
      ((dilationOp a⁻¹).continuous.comp angularFourierEquiv.continuous))
    fun φ ↦ ?_
  simp only [SchwartzMap.toLpCLM_apply]
  let g : ℝ → ℂ := fun x ↦ (|(a : ℝ)| ^ (1 / 2 : ℝ)) • φ ((a : ℝ) * x)
  have hg₁ : Integrable g volume :=
    ((φ.integrable (μ := volume)).comp_mul_left' a.ne_zero).smul (|(a : ℝ)| ^ (1 / 2 : ℝ))
  have hg₂ : MemLp g 2 volume := by
    refine (Lp.memLp (dilationOp a (φ.toLp 2))).ae_eq ?_
    have hq := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) a.ne_zero
    filter_upwards [coeFn_dilationOp a (φ.toLp 2),
      hq.ae_eq_comp (φ.coeFn_toLp 2 volume)] with x hx1 hx2
    simp only [Function.comp_apply, smul_eq_mul] at hx2; rw [hx1, hx2]
  have hdil_eq : dilationOp a (φ.toLp 2) = hg₂.toLp g := by
    apply Lp.ext
    have hq := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) a.ne_zero
    filter_upwards [coeFn_dilationOp a (φ.toLp 2),
      hq.ae_eq_comp (φ.coeFn_toLp 2 volume), hg₂.coeFn_toLp] with x hx1 hx2 hx3
    simp only [Function.comp_apply, smul_eq_mul] at hx2; rw [hx1, hx2, hx3]
  have hφ_toLp : φ.toLp 2 = (φ.memLp 2 volume).toLp φ :=
    Lp.ext ((φ.coeFn_toLp 2 volume).trans (φ.memLp 2 volume).coeFn_toLp.symm)
  rw [hdil_eq, hφ_toLp]; apply Lp.ext
  have hq := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) a⁻¹.ne_zero
  filter_upwards [coeFn_angularFourierEquiv_of_integrable hg₁ hg₂,
    coeFn_dilationOp a⁻¹ (angularFourierEquiv ((φ.memLp 2 volume).toLp φ)),
    hq.ae_eq_comp (coeFn_angularFourierEquiv_of_integrable (φ.integrable (μ := volume))
      (φ.memLp 2 volume))] with x hx1 hx2 hx3
  simp only [Function.comp_apply, smul_eq_mul] at hx3
  rw [hx1, hx2, hx3, angularFourierIntegral_eq_fourier, angularFourierIntegral_eq_fourier]
  have hf_smul : 𝓕 g (x / (2 * Real.pi)) =
      (|(a : ℝ)| ^ (1 / 2 : ℝ)) • 𝓕 (fun y : ℝ ↦ φ ((a : ℝ) • y)) (x / (2 * Real.pi)) := by
    rw [Real.fourier_eq, Real.fourier_eq, ← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only [g]; rw [smul_comm]; rfl
  rw [hf_smul, TauCeti.fourier_comp_smul φ (a : ℝ), Module.finrank_self, pow_one, smul_smul,
    Complex.real_smul, Complex.real_smul]
  have ha_pos : 0 < |(a : ℝ)| := abs_pos.mpr a.ne_zero
  have hscalar : ((|(a : ℝ)| ^ (1 / 2 : ℝ) * |(a : ℝ)|⁻¹ : ℝ) : ℂ) =
      ((|(↑a⁻¹ : ℝ)| ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    congr 1
    rw [Units.val_inv_eq_inv_val, abs_inv, Real.inv_rpow ha_pos.le, ← Real.rpow_neg_one |(a : ℝ)|,
      ← Real.rpow_add ha_pos, ← Real.rpow_neg ha_pos.le]
    congr 1; ring
  have harg : (a : ℝ)⁻¹ • (x / (2 * Real.pi)) = (↑a⁻¹ : ℝ) * x / (2 * Real.pi) := by
    rw [Units.val_inv_eq_inv_val, smul_eq_mul, mul_div_assoc]
  rw [harg, hscalar]

theorem angularFourierEquiv_symm_dilationOp (a : ℝˣ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    angularFourierEquiv.symm (dilationOp a f) = dilationOp a⁻¹ (angularFourierEquiv.symm f) := by
  apply angularFourierEquiv.injective
  rw [ContinuousLinearEquiv.apply_symm_apply, angularFourierEquiv_dilationOp, inv_inv,
    ContinuousLinearEquiv.apply_symm_apply]

/-! ### 4. Pitt's weighted $L^2$ inequality for $0 < s < 1$ -/

private lemma integrableOn_abs_rpow_Icc {r R : ℝ} (hr : -1 < r) (hR : 0 < R) :
    IntegrableOn (fun u : ℝ ↦ |u| ^ r) (Icc (-R) R) volume := by
  have hIoc_pos : IntegrableOn (fun u : ℝ ↦ |u| ^ r) (Ioc 0 R) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mp
      (intervalIntegral.intervalIntegrable_rpow' hr)).congr_fun
      (fun u hu ↦ by rw [abs_of_pos hu.1]) measurableSet_Ioc
  have hIcc_pos : IntegrableOn (fun u : ℝ ↦ |u| ^ r) (Icc 0 R) volume := by
    have hunion : Icc (0 : ℝ) R = {0} ∪ Ioc 0 R := by
      ext u; simp only [mem_Icc, mem_union, mem_singleton_iff, mem_Ioc]
      exact ⟨fun ⟨h1, h2⟩ ↦ h1.eq_or_lt.imp Eq.symm (fun hlt ↦ ⟨hlt, h2⟩),
        fun h ↦ h.elim (fun h0 ↦ ⟨h0.ge, h0 ▸ hR.le⟩) (fun ⟨h1, h2⟩ ↦ ⟨h1.le, h2⟩)⟩
    rw [hunion, integrableOn_union]; exact ⟨integrableOn_singleton (hx := by simp), hIoc_pos⟩
  have hIcc_neg : IntegrableOn (fun u : ℝ ↦ |u| ^ r) (Icc (-R) 0) volume := by
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Icc 0 R = Icc (-R) 0 := by
      ext u; simp only [mem_preimage, mem_Icc]
      constructor <;> (rintro ⟨h1, h2⟩; constructor <;> linarith)
    have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (f := fun u : ℝ ↦ |u| ^ r) (s := Icc 0 R)
    rw [hpre] at hcomp
    exact (hcomp.mpr hIcc_pos).congr_fun (fun u _ ↦ by simp [abs_neg]) measurableSet_Icc
  rw [← Icc_union_Icc_eq_Icc (by linarith : -R ≤ 0) hR.le, integrableOn_union]
  exact ⟨hIcc_neg, hIcc_pos⟩

private def pittSchurKernel (s : ℝ) (u : ℝ) : ℝ :=
  |u| ^ (-(s + 1) / 2) * |1 - u| ^ (s - 1)

private lemma pittSchurKernel_nonneg (s u : ℝ) : 0 ≤ pittSchurKernel s u :=
  mul_nonneg (Real.rpow_nonneg (abs_nonneg u) _) (Real.rpow_nonneg (abs_nonneg _) _)

/-- The one-dimensional Schur test kernel $|u|^{-(s+1)/2} |1 - u|^{s - 1}$ is Lebesgue integrable
on $\mathbb{R}$ for $0 < s < 1$. -/
theorem integrable_pittSchurKernel {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    Integrable (fun u : ℝ ↦ |u| ^ (-(s + 1) / 2) * |1 - u| ^ (s - 1)) volume := by
  have hmeas : Measurable (pittSchurKernel s) := by unfold pittSchurKernel; fun_prop
  have hIoi2 : IntegrableOn (pittSchurKernel s) (Ioi 2) volume := by
    refine ((integrableOn_Ioi_rpow_of_lt (by linarith : (s - 3) / 2 < -1) two_pos).const_mul
      ((2⁻¹ : ℝ) ^ (s - 1))).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 2 < u)
    rw [Real.norm_of_nonneg (pittSchurKernel_nonneg s u)]
    have hu_pos : 0 < u := by linarith
    have hbound : |1 - u| ^ (s - 1) ≤ (2⁻¹ : ℝ) ^ (s - 1) * u ^ (s - 1) := by
      rw [abs_sub_comm, abs_of_pos (by linarith), ← Real.mul_rpow (by positivity) hu_pos.le]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    calc
      pittSchurKernel s u = u ^ (-(s + 1) / 2) * |1 - u| ^ (s - 1) := by
        simp [pittSchurKernel, abs_of_pos hu_pos]
      _ ≤ u ^ (-(s + 1) / 2) * ((2⁻¹ : ℝ) ^ (s - 1) * u ^ (s - 1)) :=
        mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg hu_pos.le _)
      _ = (2⁻¹ : ℝ) ^ (s - 1) * (u ^ (-(s + 1) / 2) * u ^ (s - 1)) := by ring
      _ = (2⁻¹ : ℝ) ^ (s - 1) * u ^ ((s - 3) / 2) := by
        rw [← Real.rpow_add hu_pos]; congr 2; ring
  have hIci2 : IntegrableOn (pittSchurKernel s) (Ici 2) volume := by
    have hunion : Ici (2 : ℝ) = {2} ∪ Ioi 2 := by ext u; simp [le_iff_eq_or_lt, eq_comm]
    rw [hunion, integrableOn_union]; exact ⟨integrableOn_singleton (hx := by simp), hIoi2⟩
  have hIio1 : IntegrableOn (pittSchurKernel s) (Iio (-1)) volume := by
    have hdom_pos := integrableOn_Ioi_rpow_of_lt (by linarith : (s - 3) / 2 < -1) one_pos
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Ioi 1 = Iio (-1) := by ext u; simp [lt_neg]
    have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (f := fun u : ℝ ↦ u ^ ((s - 3) / 2)) (s := Ioi 1)
    rw [hpre] at hcomp
    refine (hcomp.mpr hdom_pos).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Iio] with u (hu : u < -1)
    rw [Real.norm_of_nonneg (pittSchurKernel_nonneg s u)]
    have hnu : 0 < -u := by linarith
    have hbound : |1 - u| ^ (s - 1) ≤ (-u) ^ (s - 1) := by
      rw [abs_of_pos (by linarith : 0 < 1 - u)]
      exact Real.rpow_le_rpow_of_nonpos hnu (by linarith) (by linarith)
    calc
      pittSchurKernel s u = (-u) ^ (-(s + 1) / 2) * |1 - u| ^ (s - 1) := by
        simp [pittSchurKernel, abs_of_neg (by linarith : u < 0)]
      _ ≤ (-u) ^ (-(s + 1) / 2) * (-u) ^ (s - 1) :=
        mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg hnu.le _)
      _ = (-u) ^ ((s - 3) / 2) := by rw [← Real.rpow_add hnu]; congr 1; ring
  have hIic1 : IntegrableOn (pittSchurKernel s) (Iic (-1)) volume := by
    have hunion : Iic (-1 : ℝ) = Iio (-1) ∪ {-1} := by ext u; simp [le_iff_lt_or_eq]
    rw [hunion, integrableOn_union]; exact ⟨hIio1, integrableOn_singleton (hx := by simp)⟩
  have hIcc_left : IntegrableOn (pittSchurKernel s) (Icc (-1) (1 / 2)) volume := by
    refine (((integrableOn_abs_rpow_Icc (by linarith : -1 < -(s + 1) / 2) one_pos).mono_set
      (Icc_subset_Icc_right (by norm_num))).const_mul ((2⁻¹ : ℝ) ^ (s - 1))).mono'
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u ⟨_, hu2⟩
    rw [Real.norm_of_nonneg (pittSchurKernel_nonneg s u)]
    have hbound : |1 - u| ^ (s - 1) ≤ (2⁻¹ : ℝ) ^ (s - 1) := by
      rw [abs_of_pos (by linarith : 0 < 1 - u)]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    calc
      pittSchurKernel s u ≤ |u| ^ (-(s + 1) / 2) * (2⁻¹ : ℝ) ^ (s - 1) :=
        mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg (abs_nonneg u) _)
      _ = (2⁻¹ : ℝ) ^ (s - 1) * |u| ^ (-(s + 1) / 2) := mul_comm _ _
  have hIcc_right : IntegrableOn (pittSchurKernel s) (Icc (1 / 2) 2) volume := by
    have hbase := integrableOn_abs_rpow_Icc (by linarith : -1 < s - 1) one_pos
    have hpre : (fun u : ℝ ↦ u - 1) ⁻¹' Icc (-1) 1 = Icc 0 2 := by
      ext u; simp only [mem_preimage, mem_Icc]
      constructor <;> (rintro ⟨h1, h2⟩; constructor <;> linarith)
    have hcomp := (measurePreserving_sub_right (volume : Measure ℝ) 1).integrableOn_comp_preimage
      (MeasurableEquiv.subRight (1 : ℝ)).measurableEmbedding
      (f := fun v : ℝ ↦ |v| ^ (s - 1)) (s := Icc (-1) 1)
    rw [hpre] at hcomp
    have hsub_int : IntegrableOn (fun u : ℝ ↦ |1 - u| ^ (s - 1)) (Icc 0 2) volume :=
      (hcomp.mpr hbase).congr_fun (fun u _ ↦ by dsimp only [Function.comp_apply]; rw [abs_sub_comm])
        measurableSet_Icc
    refine ((hsub_int.mono_set (Icc_subset_Icc_left (by norm_num))).const_mul
      ((2⁻¹ : ℝ) ^ (-(s + 1) / 2))).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u ⟨hu1, _⟩
    rw [Real.norm_of_nonneg (pittSchurKernel_nonneg s u)]
    have hbound : |u| ^ (-(s + 1) / 2) ≤ (2⁻¹ : ℝ) ^ (-(s + 1) / 2) := by
      rw [abs_of_pos (by linarith : 0 < u)]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    exact mul_le_mul_of_nonneg_right hbound (Real.rpow_nonneg (abs_nonneg _) _)
  rw [← integrableOn_univ]
  have huniv : (univ : Set ℝ) = Iic (-1) ∪ Icc (-1) (1 / 2) ∪ Icc (1 / 2) 2 ∪ Ici 2 := by
    ext u; simp only [mem_univ, mem_union, mem_Iic, mem_Icc, mem_Ici, true_iff]
    rcases le_total u (-1) with h1 | h1; · exact Or.inl (Or.inl (Or.inl h1))
    rcases le_total u (1 / 2) with h2 | h2; · exact Or.inl (Or.inl (Or.inr ⟨h1, h2⟩))
    rcases le_total u 2 with h3 | h3
    · exact Or.inl (Or.inr ⟨h2, h3⟩)
    · exact Or.inr h3
  rw [huniv]; exact ((hIic1.union hIcc_left).union hIcc_right).union hIci2

private def pittSchurConst (s : ℝ) : ℝ :=
  ∫ u : ℝ, pittSchurKernel s u

private lemma pittSchurConst_pos {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    0 < pittSchurConst s := by
  have hint := integrable_pittSchurKernel hs0 hs1
  have hsub : ∫ u in Icc (2 : ℝ) 3, pittSchurKernel s u ≤ pittSchurConst s :=
    setIntegral_le_integral hint (ae_of_all _ (pittSchurKernel_nonneg s))
  let c : ℝ := (3 : ℝ) ^ (-(s + 1) / 2) * (2 : ℝ) ^ (s - 1)
  have hc_pos : 0 < c := by positivity
  have hlow : ∀ u ∈ Icc (2 : ℝ) 3, c ≤ pittSchurKernel s u := by
    rintro u ⟨hu2, hu3⟩
    have hu_pos : 0 < u := by linarith
    have h1 : (3 : ℝ) ^ (-(s + 1) / 2) ≤ |u| ^ (-(s + 1) / 2) := by
      rw [abs_of_pos hu_pos]; exact Real.rpow_le_rpow_of_nonpos hu_pos hu3 (by linarith)
    have h2 : (2 : ℝ) ^ (s - 1) ≤ |1 - u| ^ (s - 1) := by
      rw [abs_sub_comm, abs_of_pos (by linarith)]
      exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
    exact mul_le_mul h1 h2 (by positivity) (Real.rpow_nonneg (abs_nonneg u) _)
  have hle_set : ∫ _ in Icc (2 : ℝ) 3, c ≤ ∫ u in Icc (2 : ℝ) 3, pittSchurKernel s u :=
    setIntegral_mono_on (integrableOn_const (hs := isCompact_Icc.measure_ne_top))
      hint.integrableOn measurableSet_Icc hlow
  have hval : ∫ _ in Icc (2 : ℝ) 3, c = c := by
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul]; ring
  linarith

private def pittRowKernel (s x y : ℝ) : ℝ :=
  |x| ^ ((1 - s) / 2) * |y| ^ (-(s + 1) / 2) * |x - y| ^ (s - 1)

private lemma pittRowKernel_nonneg (s x y : ℝ) : 0 ≤ pittRowKernel s x y :=
  mul_nonneg
    (mul_nonneg (Real.rpow_nonneg (abs_nonneg x) _) (Real.rpow_nonneg (abs_nonneg y) _))
    (Real.rpow_nonneg (abs_nonneg _) _)

private lemma measurable_pittRowKernel (s : ℝ) :
    Measurable fun p : ℝ × ℝ ↦ pittRowKernel s p.1 p.2 := by unfold pittRowKernel; fun_prop

private lemma lintegral_pittRowKernel_eq {s x : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hx : x ≠ 0) :
    (∫⁻ y : ℝ, ENNReal.ofReal (pittRowKernel s x y)) = ENNReal.ofReal (pittSchurConst s) := by
  have hx_pos : 0 < |x| := abs_pos.mpr hx
  have hscale : ∀ y : ℝ, pittRowKernel s x y = |x|⁻¹ * pittSchurKernel s (x⁻¹ * y) := by
    intro y
    let u := x⁻¹ * y
    have hy : y = x * u := (mul_inv_cancel_left₀ hx y).symm
    have hxy : |x - y| = |x| * |1 - u| := by
      have hsub : x - y = x * (1 - u) := by rw [hy]; ring
      rw [hsub, abs_mul]
    calc
      pittRowKernel s x y =
          |x| ^ ((1 - s) / 2) * (|x| * |u|) ^ (-(s + 1) / 2) * (|x| * |1 - u|) ^ (s - 1) := by
        rw [pittRowKernel, hxy, hy, abs_mul]
      _ = (|x| ^ ((1 - s) / 2) * |x| ^ (-(s + 1) / 2) * |x| ^ (s - 1)) *
            (|u| ^ (-(s + 1) / 2) * |1 - u| ^ (s - 1)) := by
        rw [Real.mul_rpow hx_pos.le (abs_nonneg u), Real.mul_rpow hx_pos.le (abs_nonneg _)]; ring
      _ = |x|⁻¹ * pittSchurKernel s u := by
        rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
        have hexp : (1 - s) / 2 + -(s + 1) / 2 + (s - 1) = -1 := by ring
        rw [hexp, Real.rpow_neg_one]; rfl
  have hint : Integrable (pittRowKernel s x) volume :=
    (((integrable_pittSchurKernel hs0 hs1).comp_mul_left' (inv_ne_zero hx)).const_mul |x|⁻¹).congr
      (ae_of_all _ fun y ↦ (hscale y).symm)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (pittRowKernel_nonneg s x))]
  congr 1
  calc
    ∫ y : ℝ, pittRowKernel s x y = ∫ y : ℝ, |x|⁻¹ * pittSchurKernel s (x⁻¹ * y) :=
      integral_congr_ae (ae_of_all _ hscale)
    _ = |x|⁻¹ * ∫ y : ℝ, pittSchurKernel s (x⁻¹ * y) := integral_const_mul _ _
    _ = pittSchurConst s := by
      rw [Measure.integral_comp_mul_left (pittSchurKernel s) x⁻¹, inv_inv, smul_eq_mul,
        inv_mul_cancel_left₀ hx_pos.ne']; rfl

/-- Schur test bound on the Riesz potential bilinear form for $0 < s < 1$. -/
private lemma pitt_riesz_lintegral_bound {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {f : ℝ → ℂ}
    (hf : AEStronglyMeasurable f volume) :
    (∫⁻ x : ℝ, ∫⁻ y : ℝ, ENNReal.ofReal (‖f x‖ * ‖f y‖ * |x - y| ^ (s - 1))) ≤
      ENNReal.ofReal (pittSchurConst s) *
        ∫⁻ x : ℝ, ENNReal.ofReal (‖f x‖ ^ 2 * |x| ^ s) := by
  let g : ℝ → ℝ := fun x ↦ ‖hf.mk f x‖
  have hg_meas : Measurable g := hf.measurable_mk.norm
  have hg_ae : ∀ᵐ x : ℝ ∂volume, ‖f x‖ = g x := by
    filter_upwards [hf.ae_eq_mk] with x hx; simp [g, hx]
  have hlhs_eq : (∫⁻ x, ∫⁻ y, ENNReal.ofReal (‖f x‖ * ‖f y‖ * |x - y| ^ (s - 1))) =
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (g x * g y * |x - y| ^ (s - 1)) := by
    refine lintegral_congr_ae ?_; filter_upwards [hg_ae] with x hx
    refine lintegral_congr_ae ?_; filter_upwards [hg_ae] with y hy; rw [hx, hy]
  have hrhs_eq : (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2 * |x| ^ s)) =
      ∫⁻ x, ENNReal.ofReal (g x ^ 2 * |x| ^ s) := by
    refine lintegral_congr_ae ?_; filter_upwards [hg_ae] with x hx; rw [hx]
  rw [hlhs_eq, hrhs_eq]
  have hpt : ∀ {x y : ℝ}, x ≠ 0 → y ≠ 0 →
      ENNReal.ofReal (g x * g y * |x - y| ^ (s - 1)) ≤ ENNReal.ofReal (2⁻¹ : ℝ) *
        (ENNReal.ofReal (g x ^ 2 * |x| ^ s) * ENNReal.ofReal (pittRowKernel s x y) +
          ENNReal.ofReal (g y ^ 2 * |y| ^ s) * ENNReal.ofReal (pittRowKernel s y x)) := by
    intro x y hx hy
    have hx_pos : 0 < |x| := abs_pos.mpr hx
    have hy_pos : 0 < |y| := abs_pos.mpr hy
    let A : ℝ := g x * |x| ^ ((s + 1) / 4) * |y| ^ (-(s + 1) / 4)
    let B : ℝ := g y * |y| ^ ((s + 1) / 4) * |x| ^ (-(s + 1) / 4)
    have hAB : A * B = g x * g y := by
      have he1 : (s + 1) / 4 + -(s + 1) / 4 = 0 := by ring
      have he2 : -(s + 1) / 4 + (s + 1) / 4 = 0 := by ring
      have hmul : A * B = (g x * g y) * (|x| ^ ((s + 1) / 4) * |x| ^ (-(s + 1) / 4)) *
          (|y| ^ (-(s + 1) / 4) * |y| ^ ((s + 1) / 4)) := by ring
      rw [hmul, ← Real.rpow_add hx_pos, ← Real.rpow_add hy_pos, he1, he2,
        Real.rpow_zero, Real.rpow_zero, mul_one, mul_one]
    have hexp1 : (s + 1) / 4 + (s + 1) / 4 = s + (1 - s) / 2 := by ring
    have hexp2 : -(s + 1) / 4 + -(s + 1) / 4 = -(s + 1) / 2 := by ring
    have hsq_row : ∀ {u v : ℝ}, 0 < |u| → 0 < |v| →
        (g u * |u| ^ ((s + 1) / 4) * |v| ^ (-(s + 1) / 4)) ^ 2 * |u - v| ^ (s - 1) =
          (g u ^ 2 * |u| ^ s) * pittRowKernel s u v := by
      intro u v hu hv
      have hm : (g u * |u| ^ ((s + 1) / 4) * |v| ^ (-(s + 1) / 4)) ^ 2 * |u - v| ^ (s - 1) =
          g u ^ 2 * (|u| ^ ((s + 1) / 4) * |u| ^ ((s + 1) / 4)) *
            (|v| ^ (-(s + 1) / 4) * |v| ^ (-(s + 1) / 4)) * |u - v| ^ (s - 1) := by ring
      rw [hm, ← Real.rpow_add hu, ← Real.rpow_add hv, hexp1, hexp2, Real.rpow_add hu]
      unfold pittRowKernel; ring
    have hamgm : g x * g y * |x - y| ^ (s - 1) ≤
        2⁻¹ * ((g x ^ 2 * |x| ^ s) * pittRowKernel s x y +
          (g y ^ 2 * |y| ^ s) * pittRowKernel s y x) := by
      rw [← hAB, ← hsq_row hx_pos hy_pos, ← hsq_row hy_pos hx_pos, abs_sub_comm y x]
      linarith [mul_le_mul_of_nonneg_right (two_mul_le_add_sq A B)
        (Real.rpow_nonneg (abs_nonneg (x - y)) (s - 1))]
    have hnn1 : 0 ≤ g x ^ 2 * |x| ^ s :=
      mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (abs_nonneg x) _)
    have hnn2 : 0 ≤ g y ^ 2 * |y| ^ s :=
      mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (abs_nonneg y) _)
    exact (ENNReal.ofReal_le_ofReal hamgm).trans_eq <| by
      rw [ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_add (mul_nonneg hnn1 (pittRowKernel_nonneg s x y))
          (mul_nonneg hnn2 (pittRowKernel_nonneg s y x)),
        ENNReal.ofReal_mul hnn1, ENNReal.ofReal_mul hnn2]
  let F₁ : ℝ × ℝ → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (g p.1 ^ 2 * |p.1| ^ s) * ENNReal.ofReal (pittRowKernel s p.1 p.2)
  let F₂ : ℝ × ℝ → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (g p.2 ^ 2 * |p.2| ^ s) * ENNReal.ofReal (pittRowKernel s p.2 p.1)
  have hF₁_meas : Measurable F₁ :=
    (by fun_prop : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (g p.1 ^ 2 * |p.1| ^ s)).mul
      (ENNReal.measurable_ofReal.comp (measurable_pittRowKernel s))
  have hF₂_meas : Measurable F₂ :=
    (by fun_prop : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (g p.2 ^ 2 * |p.2| ^ s)).mul
      (ENNReal.measurable_ofReal.comp ((measurable_pittRowKernel s).comp measurable_swap))
  let I : ℝ≥0∞ := ∫⁻ x : ℝ, ENNReal.ofReal (g x ^ 2 * |x| ^ s)
  have hterm1 : (∫⁻ x : ℝ, ∫⁻ y : ℝ, F₁ (x, y)) = ENNReal.ofReal (pittSchurConst s) * I := by
    have hcongr : (∫⁻ x : ℝ, ∫⁻ y : ℝ, F₁ (x, y)) =
        ∫⁻ x : ℝ, ENNReal.ofReal (g x ^ 2 * |x| ^ s) * ENNReal.ofReal (pittSchurConst s) := by
      refine lintegral_congr_ae ?_; filter_upwards [ae_volume_ne_zero] with x hx
      have hm : Measurable fun y : ℝ ↦ ENNReal.ofReal (pittRowKernel s x y) :=
        ENNReal.measurable_ofReal.comp ((measurable_pittRowKernel s).comp
          (measurable_const.prodMk measurable_id))
      dsimp only [F₁]; rw [lintegral_const_mul _ hm, lintegral_pittRowKernel_eq hs0 hs1 hx]
    rw [hcongr, lintegral_mul_const _ (by fun_prop), mul_comm]
  have hterm2 : (∫⁻ x : ℝ, ∫⁻ y : ℝ, F₂ (x, y)) = ENNReal.ofReal (pittSchurConst s) * I := by
    rw [lintegral_lintegral_swap hF₂_meas.aemeasurable]; exact hterm1
  calc
    (∫⁻ x, ∫⁻ y, ENNReal.ofReal (g x * g y * |x - y| ^ (s - 1))) ≤
        ∫⁻ x, ∫⁻ y, ENNReal.ofReal (2⁻¹ : ℝ) * (F₁ (x, y) + F₂ (x, y)) := by
      refine lintegral_mono_ae ?_; filter_upwards [ae_volume_ne_zero] with x hx
      refine lintegral_mono_ae ?_; filter_upwards [ae_volume_ne_zero] with y hy; exact hpt hx hy
    _ = ENNReal.ofReal (2⁻¹ : ℝ) * ((∫⁻ x, ∫⁻ y, F₁ (x, y)) + ∫⁻ x, ∫⁻ y, F₂ (x, y)) := by
      have hm_sum : ∀ x : ℝ, Measurable fun y : ℝ ↦ F₁ (x, y) + F₂ (x, y) := fun x ↦
        (hF₁_meas.comp (measurable_const.prodMk measurable_id)).add
          (hF₂_meas.comp (measurable_const.prodMk measurable_id))
      have hm1 : ∀ x : ℝ, Measurable fun y : ℝ ↦ F₁ (x, y) := fun x ↦
        hF₁_meas.comp (measurable_const.prodMk measurable_id)
      have hm_outer : Measurable fun x : ℝ ↦ ∫⁻ y : ℝ, F₁ (x, y) + F₂ (x, y) :=
        Measurable.lintegral_prod_right' (f := fun p : ℝ × ℝ ↦ F₁ p + F₂ p) (hF₁_meas.add hF₂_meas)
      simp_rw [lintegral_const_mul _ (hm_sum _)]
      rw [lintegral_const_mul _ hm_outer]; congr 1
      simp_rw [lintegral_add_left (hm1 _) _]
      exact lintegral_add_left hF₁_meas.lintegral_prod_right' _
    _ = ENNReal.ofReal (pittSchurConst s) * I := by
      rw [hterm1, hterm2, ← two_mul, ← mul_assoc, ← ENNReal.ofReal_ofNat 2,
        ← ENNReal.ofReal_mul (by positivity)]; norm_num

/-- Gaussian frequency-weighted $L^2$ identity and bound for $f \in L^1(\mathbb{R})$ and $t > 0$. -/
private lemma lintegral_angularFourier_mul_gaussian_le {f : ℝ → ℂ} (hf : Integrable f volume)
    {t : ℝ} (ht : 0 < t) :
    (∫⁻ ξ : ℝ, ENNReal.ofReal (‖angularFourierIntegral f ξ‖ ^ 2 * Real.exp (-(t * ξ ^ 2)))) ≤
      ENNReal.ofReal (Real.sqrt Real.pi * t ^ (-(1 / 2 : ℝ))) *
        ∫⁻ p : ℝ × ℝ,
          ENNReal.ofReal (‖f p.1‖ * ‖f p.2‖ * Real.exp (-((p.1 - p.2) ^ 2 / 4 / t)))
          ∂(volume.prod volume) := by
  have hcont : Continuous (angularFourierIntegral f) := continuous_angularFourierIntegral hf
  have hgauss : Integrable (fun ξ : ℝ ↦ Real.exp (-(t * ξ ^ 2))) volume := by
    simpa [neg_mul] using integrable_exp_neg_mul_sq ht
  have hint_lhs :
      Integrable (fun ξ : ℝ ↦ ‖angularFourierIntegral f ξ‖ ^ 2 * Real.exp (-(t * ξ ^ 2)))
        volume := by
    refine (hgauss.const_mul ((∫ x : ℝ, ‖f x‖) ^ 2)).mono'
      ((hcont.norm.pow 2).mul (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (norm_angularFourierIntegral_le f ξ) 2) (Real.exp_nonneg _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_lhs (ae_of_all _ fun _ ↦ by positivity)]
  let Φ : ℝ → ℝ × ℝ → ℂ := fun ξ p ↦
    (f p.1 * star (f p.2)) * (Complex.exp (Complex.I * ((p.2 - p.1 : ℝ) : ℂ) * (ξ : ℂ)) *
      Complex.exp (-(t : ℂ) * (ξ : ℂ) ^ 2))
  have hf_star := (RCLike.conjCLE (K := ℂ)).toContinuousLinearMap.integrable_comp hf
  have hfnorm_prod : Integrable (fun p : ℝ × ℝ ↦ ‖f p.1‖ * ‖f p.2‖) (volume.prod volume) :=
    hf.norm.smul_prod hf.norm
  have hΦ_meas : AEStronglyMeasurable (Function.uncurry Φ) (volume.prod (volume.prod volume)) :=
    ((hf.smul_prod hf_star).aestronglyMeasurable.comp_snd).mul
      (Continuous.aestronglyMeasurable (by fun_prop))
  have hΦ_int : Integrable (Function.uncurry Φ) (volume.prod (volume.prod volume)) := by
    refine (hgauss.smul_prod hfnorm_prod).mono' hΦ_meas (ae_of_all _ fun q ↦ ?_)
    dsimp only [Function.uncurry_def, Φ, smul_eq_mul]
    have he1 : Complex.I * ((q.2.2 - q.2.1 : ℝ) : ℂ) * (q.1 : ℂ) =
        (((q.2.2 - q.2.1) * q.1 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have he2 : -(t : ℂ) * (q.1 : ℂ) ^ 2 = ((-(t * q.1 ^ 2) : ℝ) : ℂ) := by push_cast; ring
    rw [norm_mul, norm_mul, norm_star, norm_mul, he1, Complex.norm_exp_ofReal_mul_I, one_mul,
      he2, Complex.norm_exp, Complex.ofReal_re, mul_comm (Real.exp _)]
  have hslice_ξ : ∀ ξ : ℝ,
      ((‖angularFourierIntegral f ξ‖ ^ 2 * Real.exp (-(t * ξ ^ 2)) : ℝ) : ℂ) =
        ∫ p : ℝ × ℝ, Φ ξ p ∂(volume.prod volume) := fun ξ ↦ by
    have hconj : star (angularFourierIntegral f ξ) =
        ∫ y : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * (y : ℂ)) * star (f y) := by
      rw [angularFourierIntegral_def]; change starRingEnd ℂ _ = _; rw [← integral_conj]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only; rw [map_mul, ← Complex.exp_conj]; congr 1; congr 1; simp
    have hnorm_sq : ((‖angularFourierIntegral f ξ‖ ^ 2 : ℝ) : ℂ) =
        angularFourierIntegral f ξ * star (angularFourierIntegral f ξ) := by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [Complex.ofReal_mul, hnorm_sq, hconj, angularFourierIntegral_def, ← integral_prod_mul,
      ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_); dsimp only [Φ]
    have hexp_eq : Complex.exp (-Complex.I * (ξ : ℂ) * (p.1 : ℂ)) *
        Complex.exp (Complex.I * (ξ : ℂ) * (p.2 : ℂ)) =
        Complex.exp (Complex.I * ((p.2 - p.1 : ℝ) : ℂ) * (ξ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hexp_t : ((Real.exp (-(t * ξ ^ 2)) : ℝ) : ℂ) = Complex.exp (-(t : ℂ) * (ξ : ℂ) ^ 2) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [hexp_t, ← hexp_eq]; ring
  have hswap :
      ((∫ ξ : ℝ, ‖angularFourierIntegral f ξ‖ ^ 2 * Real.exp (-(t * ξ ^ 2)) : ℝ) : ℂ) =
        ∫ p : ℝ × ℝ, (f p.1 * star (f p.2)) * ((Real.pi / (t : ℂ)) ^ (1 / 2 : ℂ) *
          Complex.exp (-((p.2 - p.1 : ℝ) : ℂ) ^ 2 / (4 * (t : ℂ)))) ∂(volume.prod volume) := by
    rw [← integral_complex_ofReal, integral_congr_ae (ae_of_all _ hslice_ξ),
      integral_integral_swap hΦ_int]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_); dsimp only [Φ]
    rw [integral_const_mul, fourierIntegral_gaussian (by simpa using ht : 0 < (t : ℂ).re)]
  have hint_rhs_prod : Integrable (fun p : ℝ × ℝ ↦
      ‖f p.1‖ * ‖f p.2‖ * Real.exp (-((p.1 - p.2) ^ 2 / 4 / t))) (volume.prod volume) := by
    refine hfnorm_prod.mono'
      (hfnorm_prod.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop)))
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hq_nn : 0 ≤ (p.1 - p.2) ^ 2 / 4 / t := by positivity
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hq_nn))
  have hreal_le : ∫ ξ : ℝ, ‖angularFourierIntegral f ξ‖ ^ 2 * Real.exp (-(t * ξ ^ 2)) ≤
      (Real.sqrt Real.pi * t ^ (-(1 / 2 : ℝ))) *
        ∫ p : ℝ × ℝ, ‖f p.1‖ * ‖f p.2‖ * Real.exp (-((p.1 - p.2) ^ 2 / 4 / t))
          ∂(volume.prod volume) := by
    have hnn_int : 0 ≤ ∫ ξ : ℝ, ‖angularFourierIntegral f ξ‖ ^ 2 * Real.exp (-(t * ξ ^ 2)) :=
      integral_nonneg (fun _ ↦ by positivity)
    calc
      ∫ ξ : ℝ, ‖angularFourierIntegral f ξ‖ ^ 2 * Real.exp (-(t * ξ ^ 2)) =
          ‖((∫ ξ : ℝ, ‖angularFourierIntegral f ξ‖ ^ 2 * Real.exp (-(t * ξ ^ 2)) : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg hnn_int]
      _ ≤ ∫ p : ℝ × ℝ, ‖(f p.1 * star (f p.2)) * ((Real.pi / (t : ℂ)) ^ (1 / 2 : ℂ) *
            Complex.exp (-((p.2 - p.1 : ℝ) : ℂ) ^ 2 / (4 * (t : ℂ))))‖ ∂(volume.prod volume) := by
        rw [hswap]; exact norm_integral_le_integral_norm _
      _ = ∫ p : ℝ × ℝ, (Real.sqrt Real.pi * t ^ (-(1 / 2 : ℝ))) *
            (‖f p.1‖ * ‖f p.2‖ * Real.exp (-((p.1 - p.2) ^ 2 / 4 / t))) ∂(volume.prod volume) := by
        refine integral_congr_ae (ae_of_all _ fun p ↦ ?_); dsimp only
        have hcpow : ‖(Real.pi / (t : ℂ)) ^ (1 / 2 : ℂ)‖ =
            Real.sqrt Real.pi * t ^ (-(1 / 2 : ℝ)) := by
          have hc1 : (Real.pi / (t : ℂ)) = ((Real.pi / t : ℝ) : ℂ) := by push_cast; rfl
          have hc2 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
          rw [hc1, hc2, ← Complex.ofReal_cpow (by positivity), Complex.norm_real,
            Real.norm_of_nonneg (by positivity), div_eq_mul_inv,
            Real.mul_rpow Real.pi_pos.le (inv_nonneg.mpr ht.le), ← Real.sqrt_eq_rpow,
            Real.inv_rpow ht.le, ← Real.rpow_neg ht.le]
        have harg : -((p.2 - p.1 : ℝ) : ℂ) ^ 2 / (4 * (t : ℂ)) =
            ((-((p.1 - p.2) ^ 2 / 4 / t) : ℝ) : ℂ) := by push_cast; ring
        rw [norm_mul, norm_mul, norm_star, norm_mul, hcpow, harg, Complex.norm_exp,
          Complex.ofReal_re]; ring
      _ = _ := integral_const_mul _ _
  exact (ENNReal.ofReal_le_ofReal hreal_le).trans_eq <| by
    rw [ENNReal.ofReal_mul (by positivity),
      ofReal_integral_eq_lintegral_ofReal hint_rhs_prod (ae_of_all _ fun _ ↦ by positivity)]

private def pittConst (s : ℝ) : ℝ :=
  (Real.Gamma (s / 2))⁻¹ * Real.sqrt Real.pi * (2 : ℝ) ^ (1 - s) *
    Real.Gamma ((1 - s) / 2) * pittSchurConst s

private lemma pittConst_pos {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) : 0 < pittConst s := by
  have hΓ1 : 0 < Real.Gamma (s / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hΓ2 : 0 < Real.Gamma ((1 - s) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hM : 0 < pittSchurConst s := pittSchurConst_pos hs0 hs1
  unfold pittConst; positivity

private lemma ae_prod_ne_diag : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), p.1 ≠ p.2 := by
  rw [ae_iff]
  have hmeas : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  have heq : {a : ℝ × ℝ | ¬a.1 ≠ a.2} = {p : ℝ × ℝ | p.1 = p.2} := by ext p; simp
  rw [heq, Measure.prod_apply hmeas]; simp

/-- Step 3: Pitt's `lintegral` inequality for every $f \in L^1(\mathbb{R})$. -/
private lemma pitt_lintegral_of_integrable {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {f : ℝ → ℂ}
    (hf : Integrable f volume) :
    (∫⁻ ξ : ℝ, ENNReal.ofReal (‖angularFourierIntegral f ξ‖ ^ 2 * |ξ| ^ (-s))) ≤
      ENNReal.ofReal (pittConst s) *
        ∫⁻ x : ℝ, ENNReal.ofReal (‖f x‖ ^ 2 * |x| ^ s) := by
  have hcont : Continuous (angularFourierIntegral f) := continuous_angularFourierIntegral hf
  have hΓs : 0 < Real.Gamma (s / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hΓ1s : 0 < Real.Gamma ((1 - s) / 2) := Real.Gamma_pos_of_pos (by linarith)
  let μIoi : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let μ2 : Measure (ℝ × ℝ) := volume.prod volume
  let G : ℝ → ℝ → ℝ≥0∞ := fun t ξ ↦
    ENNReal.ofReal (‖angularFourierIntegral f ξ‖ ^ 2 * Real.exp (-(t * ξ ^ 2)))
  have hlhs_gamma :
      (∫⁻ ξ : ℝ, ENNReal.ofReal (‖angularFourierIntegral f ξ‖ ^ 2 * |ξ| ^ (-s))) =
        ENNReal.ofReal (Real.Gamma (s / 2))⁻¹ *
          ∫⁻ t, ENNReal.ofReal (t ^ (s / 2 - 1)) * (∫⁻ ξ : ℝ, G t ξ) ∂μIoi := by
    have hpt : ∀ {ξ : ℝ}, ξ ≠ 0 →
        ENNReal.ofReal (‖angularFourierIntegral f ξ‖ ^ 2 * |ξ| ^ (-s)) =
          ENNReal.ofReal (Real.Gamma (s / 2))⁻¹ *
            ∫⁻ t, ENNReal.ofReal (t ^ (s / 2 - 1)) * G t ξ ∂μIoi := by
      intro ξ hξ
      have hξ_pos : 0 < |ξ| := abs_pos.mpr hξ
      have hξ2_pos : 0 < ξ ^ 2 := sq_pos_of_ne_zero hξ
      have hint_t := TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := s / 2) (by linarith)
        hξ2_pos
      have heuler := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := s / 2) (by linarith) hξ2_pos
      have hrpow : (1 / ξ ^ 2) ^ (s / 2) = |ξ| ^ (-s) := by
        have h1 : 1 / ξ ^ 2 = |ξ| ^ (-2 : ℝ) := by
          rw [one_div, ← sq_abs, ← Real.rpow_natCast |ξ| 2, ← Real.rpow_neg hξ_pos.le]; norm_num
        rw [h1, ← Real.rpow_mul hξ_pos.le]; congr 1; ring
      have habs_eq : |ξ| ^ (-s) = (Real.Gamma (s / 2))⁻¹ *
          ∫ t in Ioi (0 : ℝ), t ^ (s / 2 - 1) * Real.exp (-(ξ ^ 2 * t)) := by
        rw [heuler, hrpow]; field_simp [hΓs.ne']
      have hnn_t : ∀ᵐ t ∂μIoi, 0 ≤ t ^ (s / 2 - 1) * Real.exp (-(ξ ^ 2 * t)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
        exact mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_nonneg _)
      rw [ENNReal.ofReal_mul (sq_nonneg _), habs_eq, ENNReal.ofReal_mul (by positivity),
        ofReal_integral_eq_lintegral_ofReal hint_t hnn_t, ← mul_assoc,
        mul_comm (ENNReal.ofReal (‖angularFourierIntegral f ξ‖ ^ 2)), mul_assoc,
        ← lintegral_const_mul _ (by fun_prop)]
      congr 1; refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      dsimp only [G]
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _),
        ENNReal.ofReal_mul (sq_nonneg _), mul_comm (ξ ^ 2) t]; ring
    have hmeas_ξt : Measurable fun q : ℝ × ℝ ↦ ENNReal.ofReal (q.2 ^ (s / 2 - 1)) * G q.2 q.1 := by
      unfold G; fun_prop
    calc
      (∫⁻ ξ : ℝ, ENNReal.ofReal (‖angularFourierIntegral f ξ‖ ^ 2 * |ξ| ^ (-s))) =
          ∫⁻ ξ : ℝ, ENNReal.ofReal (Real.Gamma (s / 2))⁻¹ *
            ∫⁻ t, ENNReal.ofReal (t ^ (s / 2 - 1)) * G t ξ ∂μIoi := by
        refine lintegral_congr_ae ?_; filter_upwards [ae_volume_ne_zero] with ξ hξ; exact hpt hξ
      _ = ENNReal.ofReal (Real.Gamma (s / 2))⁻¹ *
            ∫⁻ t, ENNReal.ofReal (t ^ (s / 2 - 1)) * (∫⁻ ξ : ℝ, G t ξ) ∂μIoi := by
        rw [lintegral_const_mul _ hmeas_ξt.lintegral_prod_right',
          lintegral_lintegral_swap hmeas_ξt.aemeasurable]
        congr 1; refine lintegral_congr_ae (ae_of_all _ fun t ↦ ?_)
        exact lintegral_const_mul (ENNReal.ofReal (t ^ (s / 2 - 1))) (by unfold G; fun_prop)
  let g : ℝ → ℝ := fun x ↦ ‖hf.aestronglyMeasurable.mk f x‖
  have hg_meas : Measurable g := hf.aestronglyMeasurable.measurable_mk.norm
  have hg_nn : ∀ x : ℝ, 0 ≤ g x := fun _ ↦ norm_nonneg _
  have hg_ae_prod : ∀ᵐ p : ℝ × ℝ ∂μ2, ‖f p.1‖ * ‖f p.2‖ = g p.1 * g p.2 := by
    have hae := hf.aestronglyMeasurable.ae_eq_mk
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp hae,
      Measure.quasiMeasurePreserving_snd.ae_eq_comp hae] with p h1 h2
    simp only [Function.comp_apply] at h1 h2; simp [g, h1, h2]
  have hmeas_tp : Measurable fun q : ℝ × (ℝ × ℝ) ↦
      ENNReal.ofReal (g q.2.1 * g q.2.2) *
        ENNReal.ofReal (q.1 ^ (-((1 - s) / 2 + 1)) *
          Real.exp (-((q.2.1 - q.2.2) ^ 2 / 4 / q.1))) := by fun_prop
  have hstep_gauss :
      (∫⁻ t, ENNReal.ofReal (t ^ (s / 2 - 1)) * (∫⁻ ξ : ℝ, G t ξ) ∂μIoi) ≤
        ENNReal.ofReal (Real.sqrt Real.pi) *
          ∫⁻ t, (∫⁻ p : ℝ × ℝ, ENNReal.ofReal (g p.1 * g p.2) *
            ENNReal.ofReal (t ^ (-((1 - s) / 2 + 1)) *
              Real.exp (-((p.1 - p.2) ^ 2 / 4 / t))) ∂μ2) ∂μIoi := by
    refine (lintegral_mono_ae ?_).trans_eq (lintegral_const_mul _ hmeas_tp.lintegral_prod_right')
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have h1 : ENNReal.ofReal (t ^ (s / 2 - 1)) * (∫⁻ ξ : ℝ, G t ξ) ≤
        ENNReal.ofReal (t ^ (s / 2 - 1)) *
          (ENNReal.ofReal (Real.sqrt Real.pi * t ^ (-(1 / 2 : ℝ))) *
            ∫⁻ p : ℝ × ℝ,
              ENNReal.ofReal (‖f p.1‖ * ‖f p.2‖ * Real.exp (-((p.1 - p.2) ^ 2 / 4 / t))) ∂μ2) := by
      gcongr; exact lintegral_angularFourier_mul_gaussian_le hf ht
    refine h1.trans (le_of_eq ?_)
    have hexp_t : t ^ (s / 2 - 1) * (Real.sqrt Real.pi * t ^ (-(1 / 2 : ℝ))) =
        Real.sqrt Real.pi * t ^ (-((1 - s) / 2 + 1)) := by
      calc
        t ^ (s / 2 - 1) * (Real.sqrt Real.pi * t ^ (-(1 / 2 : ℝ))) =
            Real.sqrt Real.pi * (t ^ (s / 2 - 1) * t ^ (-(1 / 2 : ℝ))) := by ring
        _ = Real.sqrt Real.pi * t ^ (-((1 - s) / 2 + 1)) := by
          rw [← Real.rpow_add ht]; congr 2; ring
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), hexp_t,
      ENNReal.ofReal_mul (by positivity), mul_assoc]
    congr 1
    have hcongr_g :
        (∫⁻ p : ℝ × ℝ,
            ENNReal.ofReal (‖f p.1‖ * ‖f p.2‖ * Real.exp (-((p.1 - p.2) ^ 2 / 4 / t))) ∂μ2) =
          ∫⁻ p : ℝ × ℝ,
            ENNReal.ofReal (g p.1 * g p.2 * Real.exp (-((p.1 - p.2) ^ 2 / 4 / t))) ∂μ2 := by
      refine lintegral_congr_ae ?_; filter_upwards [hg_ae_prod] with p hp; rw [hp]
    rw [hcongr_g, ← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_congr_ae (ae_of_all _ fun p ↦ ?_); dsimp only
    rw [ENNReal.ofReal_mul (mul_nonneg (hg_nn p.1) (hg_nn p.2)),
      ← mul_assoc, mul_comm (ENNReal.ofReal (t ^ _)), mul_assoc,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _)]
  have heval_tp :
      (∫⁻ t, (∫⁻ p : ℝ × ℝ, ENNReal.ofReal (g p.1 * g p.2) *
          ENNReal.ofReal (t ^ (-((1 - s) / 2 + 1)) *
            Real.exp (-((p.1 - p.2) ^ 2 / 4 / t))) ∂μ2) ∂μIoi) =
        ENNReal.ofReal ((2 : ℝ) ^ (1 - s) * Real.Gamma ((1 - s) / 2)) *
          ∫⁻ x : ℝ, ∫⁻ y : ℝ, ENNReal.ofReal (‖f x‖ * ‖f y‖ * |x - y| ^ (s - 1)) := by
    rw [lintegral_lintegral_swap hmeas_tp.aemeasurable]
    have hcongr_p :
        (∫⁻ p : ℝ × ℝ, (∫⁻ t, ENNReal.ofReal (g p.1 * g p.2) *
            ENNReal.ofReal (t ^ (-((1 - s) / 2 + 1)) *
              Real.exp (-((p.1 - p.2) ^ 2 / 4 / t))) ∂μIoi) ∂μ2) =
          ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((2 : ℝ) ^ (1 - s) * Real.Gamma ((1 - s) / 2)) *
            ENNReal.ofReal (‖f p.1‖ * ‖f p.2‖ * |p.1 - p.2| ^ (s - 1)) ∂μ2 := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_prod_ne_diag, hg_ae_prod] with p hp_ne hp_g
      have hdiff_pos : 0 < |p.1 - p.2| := abs_pos.mpr (sub_ne_zero.mpr hp_ne)
      have hr_pos : 0 < (p.1 - p.2) ^ 2 / 4 := by
        have hsq : 0 < (p.1 - p.2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hp_ne); positivity
      have hint_inv := TauCeti.integrableOn_rpow_mul_exp_neg_div_Ioi
        (a := (1 - s) / 2) (by linarith) hr_pos
      have heuler_inv := TauCeti.integral_rpow_mul_exp_neg_div_Ioi
        (a := (1 - s) / 2) (by linarith) hr_pos
      have hnn_inv : ∀ᵐ t ∂μIoi,
          0 ≤ t ^ (-((1 - s) / 2 + 1)) * Real.exp (-((p.1 - p.2) ^ 2 / 4 / t)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
        exact mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_nonneg _)
      have hrpow_inv : (1 / ((p.1 - p.2) ^ 2 / 4)) ^ ((1 - s) / 2) =
          (2 : ℝ) ^ (1 - s) * |p.1 - p.2| ^ (s - 1) := by
        have h1 : 1 / ((p.1 - p.2) ^ 2 / 4) = (2 : ℝ) ^ (2 : ℝ) * |p.1 - p.2| ^ (-2 : ℝ) := by
          have hb : (1 / ((p.1 - p.2) ^ 2 / 4)) = 4 * (|p.1 - p.2| ^ 2)⁻¹ := by
            rw [← sq_abs]; field_simp [hdiff_pos.ne']
          rw [hb, ← Real.rpow_natCast |p.1 - p.2| 2, ← Real.rpow_neg hdiff_pos.le]; norm_num
        rw [h1, Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul two_pos.le, ← Real.rpow_mul hdiff_pos.le]
        congr 1 <;> (congr 1; ring)
      rw [lintegral_const_mul _ (by fun_prop),
        ← ofReal_integral_eq_lintegral_ofReal hint_inv hnn_inv, heuler_inv, hrpow_inv, ← hp_g]
      have hreal_prod :
          (‖f p.1‖ * ‖f p.2‖) * ((2 : ℝ) ^ (1 - s) * |p.1 - p.2| ^ (s - 1) *
            Real.Gamma ((1 - s) / 2)) =
          ((2 : ℝ) ^ (1 - s) * Real.Gamma ((1 - s) / 2)) *
            (‖f p.1‖ * ‖f p.2‖ * |p.1 - p.2| ^ (s - 1)) := by ring
      rw [← ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (norm_nonneg _)), hreal_prod,
        ENNReal.ofReal_mul (by positivity)]
    have hmeas_prod_f : AEMeasurable
        (fun p : ℝ × ℝ ↦ ENNReal.ofReal (‖f p.1‖ * ‖f p.2‖ * |p.1 - p.2| ^ (s - 1))) μ2 :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        ((hf.aestronglyMeasurable.norm.aemeasurable.comp_fst.mul
          hf.aestronglyMeasurable.norm.aemeasurable.comp_snd).mul
          (Measurable.aemeasurable (by fun_prop)))
    rw [hcongr_p, lintegral_const_mul'' _ hmeas_prod_f, lintegral_prod _ hmeas_prod_f]
  calc
    (∫⁻ ξ : ℝ, ENNReal.ofReal (‖angularFourierIntegral f ξ‖ ^ 2 * |ξ| ^ (-s))) =
        ENNReal.ofReal (Real.Gamma (s / 2))⁻¹ *
          ∫⁻ t, ENNReal.ofReal (t ^ (s / 2 - 1)) * (∫⁻ ξ : ℝ, G t ξ) ∂μIoi := hlhs_gamma
    _ ≤ ENNReal.ofReal (Real.Gamma (s / 2))⁻¹ *
          (ENNReal.ofReal (Real.sqrt Real.pi) *
            (ENNReal.ofReal ((2 : ℝ) ^ (1 - s) * Real.Gamma ((1 - s) / 2)) *
              ∫⁻ x : ℝ, ∫⁻ y : ℝ, ENNReal.ofReal (‖f x‖ * ‖f y‖ * |x - y| ^ (s - 1)))) := by
      gcongr; exact hstep_gauss.trans_eq (by rw [heval_tp])
    _ ≤ ENNReal.ofReal (Real.Gamma (s / 2))⁻¹ *
          (ENNReal.ofReal (Real.sqrt Real.pi) *
            (ENNReal.ofReal ((2 : ℝ) ^ (1 - s) * Real.Gamma ((1 - s) / 2)) *
              (ENNReal.ofReal (pittSchurConst s) *
                ∫⁻ x : ℝ, ENNReal.ofReal (‖f x‖ ^ 2 * |x| ^ s)))) := by
      gcongr; exact pitt_riesz_lintegral_bound hs0 hs1 hf.aestronglyMeasurable
    _ = ENNReal.ofReal (pittConst s) * ∫⁻ x : ℝ, ENNReal.ofReal (‖f x‖ ^ 2 * |x| ^ s) := by
      simp only [pittConst, ← mul_assoc]; congr 1
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

/-- **Pitt's weighted $L^2$ inequality (extended lower Lebesgue integral form)**: for every
$s \in (0, 1)$, there exists a constant $C > 0$ such that for all $f \in L^2(\mathbb{R})$,
$$\int_{\mathbb{R}}^\ast |\mathcal{F}f(x)|^2 |x|^{-s}\,dx \le
  C \int_{\mathbb{R}}^\ast |f(x)|^2 |x|^s\,dx.$$ -/
theorem pitt_lintegral_inequality {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ C > 0, ∀ f : Lp ℂ 2 (volume : Measure ℝ),
      (∫⁻ x : ℝ, ENNReal.ofReal (‖angularFourierEquiv f x‖ ^ 2 * |x| ^ (-s))) ≤
        ENNReal.ofReal C * ∫⁻ x : ℝ, ENNReal.ofReal (‖f x‖ ^ 2 * |x| ^ s) := by
  refine ⟨pittConst s, pittConst_pos hs0 hs1, fun f ↦ ?_⟩
  have hf2 : MemLp f 2 volume := Lp.memLp f
  have hex : ∀ n : ℕ, ∃ E : Set ℝ, MeasurableSet E ∧ volume E < ∞ ∧
      eLpNorm (Eᶜ.indicator (f : ℝ → ℂ)) 2 volume < ((n : ℝ≥0∞) + 1)⁻¹ :=
    fun n ↦ hf2.exists_eLpNorm_indicator_compl_lt ENNReal.ofNat_ne_top (by simp)
  choose E hE_meas hE_fin hE_compl using hex
  let fn : ℕ → ℝ → ℂ := fun n ↦ (E n).indicator f
  have hfn_int : ∀ n : ℕ, Integrable (fn n) volume := fun n ↦ by
    rw [integrable_indicator_iff (hE_meas n)]
    let _ : IsFiniteMeasure (volume.restrict (E n)) := ⟨by simpa using hE_fin n⟩
    exact (hf2.restrict (E n)).integrable one_le_two
  have hfn_mem2 : ∀ n : ℕ, MemLp (fn n) 2 volume :=
    fun n ↦ hf2.indicator (hE_meas n).nullMeasurableSet
  let fnLp : ℕ → Lp ℂ 2 (volume : Measure ℝ) := fun n ↦ (hfn_mem2 n).toLp (fn n)
  have hfn_tendsto : Tendsto fnLp atTop (𝓝 f) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm' fnLp f]
    have hinv_zero : Tendsto (fun n : ℕ ↦ ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) :=
      (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
        simp [Function.comp_apply]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv_zero
      (Eventually.of_forall fun _ ↦ bot_le) (Eventually.of_forall fun n ↦ ?_)
    have hae_diff : ⇑(fnLp n) - ⇑f =ᵐ[volume] -((E n)ᶜ.indicator (f : ℝ → ℂ)) := by
      filter_upwards [(hfn_mem2 n).coeFn_toLp] with x hx
      change (fnLp n : ℝ → ℂ) x - (f : ℝ → ℂ) x = -((E n)ᶜ.indicator (f : ℝ → ℂ) x)
      rw [hx]; dsimp only [fn]; by_cases hxE : x ∈ E n <;> simp [hxE]
    rw [eLpNorm_congr_ae hae_diff, eLpNorm_neg]; exact (hE_compl n).le
  have hF_tendsto : Tendsto (fun n : ℕ ↦ angularFourierEquiv (fnLp n)) atTop
      (𝓝 (angularFourierEquiv f)) :=
    (angularFourierEquiv.continuous.tendsto f).comp hfn_tendsto
  obtain ⟨ns, _, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hF_tendsto).exists_seq_tendsto_ae
  have hae_F_eq : ∀ᵐ x : ℝ ∂volume, ∀ k : ℕ,
      angularFourierEquiv (fnLp (ns k)) x = angularFourierIntegral (fn (ns k)) x :=
    ae_all_iff.mpr fun k ↦ coeFn_angularFourierEquiv_of_integrable (hfn_int (ns k))
      (hfn_mem2 (ns k))
  have hae_lim : ∀ᵐ x : ℝ ∂volume,
      ENNReal.ofReal (‖angularFourierEquiv f x‖ ^ 2 * |x| ^ (-s)) ≤
        liminf (fun k : ℕ ↦
          ENNReal.ofReal (‖angularFourierIntegral (fn (ns k)) x‖ ^ 2 * |x| ^ (-s))) atTop := by
    filter_upwards [hns_ae, hae_F_eq] with x hx hx_eq
    have hcont_x : Continuous fun z : ℂ ↦ ENNReal.ofReal (‖z‖ ^ 2 * |x| ^ (-s)) :=
      ENNReal.continuous_ofReal.comp ((continuous_norm.pow 2).mul continuous_const)
    have htend : Tendsto
        (fun k : ℕ ↦ ENNReal.ofReal (‖angularFourierIntegral (fn (ns k)) x‖ ^ 2 * |x| ^ (-s)))
        atTop (𝓝 (ENNReal.ofReal (‖angularFourierEquiv f x‖ ^ 2 * |x| ^ (-s)))) :=
      ((hcont_x.tendsto (angularFourierEquiv f x)).comp hx).congr fun k ↦ by
        simp only [Function.comp_apply, hx_eq k]
    exact htend.liminf_eq.symm.le
  have hmeas_seq : ∀ k : ℕ, AEMeasurable
      (fun x : ℝ ↦ ENNReal.ofReal (‖angularFourierIntegral (fn (ns k)) x‖ ^ 2 * |x| ^ (-s)))
      volume := fun k ↦ by
    have hc := continuous_angularFourierIntegral (hfn_int (ns k)); fun_prop
  have hrhs_bound : ∀ k : ℕ,
      (∫⁻ x : ℝ, ENNReal.ofReal (‖angularFourierIntegral (fn (ns k)) x‖ ^ 2 * |x| ^ (-s))) ≤
        ENNReal.ofReal (pittConst s) * ∫⁻ x : ℝ, ENNReal.ofReal (‖f x‖ ^ 2 * |x| ^ s) := fun k ↦ by
    refine (pitt_lintegral_of_integrable hs0 hs1 (hfn_int (ns k))).trans ?_
    gcongr with x
    change ‖(E (ns k)).indicator (f : ℝ → ℂ) x‖ ≤ ‖(f : ℝ → ℂ) x‖
    by_cases hxE : x ∈ E (ns k) <;> simp [hxE]
  calc
    (∫⁻ x : ℝ, ENNReal.ofReal (‖angularFourierEquiv f x‖ ^ 2 * |x| ^ (-s))) ≤
        ∫⁻ x : ℝ, liminf (fun k : ℕ ↦
          ENNReal.ofReal (‖angularFourierIntegral (fn (ns k)) x‖ ^ 2 * |x| ^ (-s))) atTop :=
      lintegral_mono_ae hae_lim
    _ ≤ liminf (fun k : ℕ ↦ ∫⁻ x : ℝ,
          ENNReal.ofReal (‖angularFourierIntegral (fn (ns k)) x‖ ^ 2 * |x| ^ (-s))) atTop :=
      lintegral_liminf_le' hmeas_seq
    _ ≤ ENNReal.ofReal (pittConst s) * ∫⁻ x : ℝ, ENNReal.ofReal (‖f x‖ ^ 2 * |x| ^ s) :=
      liminf_le_of_frequently_le' (Frequently.of_forall hrhs_bound)

/-- Any function in $H_\sigma = L^2(\mathbb{R}, |x|^{-\sigma}\,dx)$ whose oppositely weighted
square $x \mapsto \|f(x)\|^2 |x|^\sigma$ is Lebesgue integrable also belongs to unweighted
$L^2(\mathbb{R})$, since $2 \le |x|^{-\sigma} + |x|^\sigma$ for all $x \neq 0$. -/
theorem memLp_volume_of_memLp_measureH_of_integrable {σ : ℝ} {f : ℝ → ℂ}
    (hfH : MemLp f 2 (measureH σ))
    (hconv : Integrable (fun x : ℝ ↦ ‖f x‖ ^ 2 * |x| ^ σ) volume) :
    MemLp f 2 volume := by
  obtain ⟨hmeas, hint_neg⟩ := (memLp_two_measureH_iff σ).mp hfH
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  refine ((hint_neg.add hconv).const_mul (2 : ℝ)⁻¹).mono' (hmeas.norm.pow 2) ?_
  filter_upwards [ae_volume_ne_zero] with x hx0
  simp only [Pi.add_apply]; rw [Real.norm_of_nonneg (sq_nonneg ‖f x‖)]
  have ha : 0 < |x| ^ σ := Real.rpow_pos_of_pos (abs_pos.mpr hx0) σ
  have hamgm : 2 ≤ |x| ^ (-σ) + |x| ^ σ := by
    rw [Real.rpow_neg (abs_nonneg x) σ]; nlinarith [sq_nonneg (|x| ^ σ - 1), mul_inv_cancel₀ ha.ne']
  nlinarith [mul_le_mul_of_nonneg_left hamgm (sq_nonneg ‖f x‖)]

/-- **Pitt's weighted $L^2$ inequality on $L^2(\mathbb{R})$**: for $0 < s < 1$, there exists
$C > 0$ such that whenever $f \in L^2(\mathbb{R})$ has $\|f(x)\|^2 |x|^s$ integrable on
$\mathbb{R}$, its angular Fourier transform $\mathcal{F}f$ lies in $H_s$ and satisfies
$\int_{\mathbb{R}} \|\mathcal{F}f(x)\|^2 |x|^{-s}\,dx \le C \int_{\mathbb{R}} \|f(x)\|^2
|x|^s\,dx$. -/
theorem pitt_fourier_inequality_of_lp {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ C > 0, ∀ (f : Lp ℂ 2 (volume : Measure ℝ)),
      Integrable (fun x : ℝ ↦ ‖f x‖ ^ 2 * |x| ^ s) volume →
      MemLp (angularFourierEquiv f) 2 (measureH s) ∧
        Integrable (fun x : ℝ ↦ ‖angularFourierEquiv f x‖ ^ 2 * |x| ^ (-s)) volume ∧
        (∫ x : ℝ, ‖angularFourierEquiv f x‖ ^ 2 * |x| ^ (-s)) ≤
          C * ∫ x : ℝ, ‖f x‖ ^ 2 * |x| ^ s := by
  obtain ⟨C, hCpos, hC⟩ := pitt_lintegral_inequality hs0 hs1
  refine ⟨C, hCpos, fun f hconv ↦ ?_⟩
  have hrhs_nn : ∀ x : ℝ, 0 ≤ ‖f x‖ ^ 2 * |x| ^ s :=
    fun x ↦ mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (abs_nonneg x) s)
  have hlhs_nn : ∀ x : ℝ, 0 ≤ ‖angularFourierEquiv f x‖ ^ 2 * |x| ^ (-s) :=
    fun x ↦ mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (abs_nonneg x) (-s))
  have hrhs_eq := (ofReal_integral_eq_lintegral_ofReal hconv (ae_of_all _ hrhs_nn)).symm
  have hbound :
      (∫⁻ x : ℝ, ENNReal.ofReal (‖angularFourierEquiv f x‖ ^ 2 * |x| ^ (-s))) ≤
        ENNReal.ofReal (C * ∫ x : ℝ, ‖f x‖ ^ 2 * |x| ^ s) :=
    (hC f).trans_eq (by rw [hrhs_eq, ENNReal.ofReal_mul hCpos.le])
  have hmeas_F : AEStronglyMeasurable (angularFourierEquiv f) volume :=
    Lp.aestronglyMeasurable (angularFourierEquiv f)
  have hint_lhs : Integrable (fun x : ℝ ↦ ‖angularFourierEquiv f x‖ ^ 2 * |x| ^ (-s)) volume := by
    refine ⟨(hmeas_F.norm.pow 2).mul (Measurable.aestronglyMeasurable (by fun_prop)), ?_⟩
    rw [HasFiniteIntegral]
    exact (lintegral_congr_ae (ae_of_all _ fun x ↦ Real.eNorm_eq_ofReal (hlhs_nn x))).trans_lt
      (hbound.trans_lt ENNReal.ofReal_lt_top)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_lhs (ae_of_all _ hlhs_nn)] at hbound
  exact ⟨(memLp_two_measureH_iff s).mpr ⟨hmeas_F, hint_lhs⟩, hint_lhs,
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hCpos.le (integral_nonneg hrhs_nn))).mp hbound⟩

/-- **Pitt's weighted $L^2$ inequality for $f \in H_s$**: for every $s \in (0, 1)$, there exists a
constant $C > 0$ such that for every $f \in H_s$ whose weighted square $x \mapsto \|f(x)\|^2 |x|^s$
is Lebesgue integrable, $f$ automatically belongs to $L^2(\mathbb{R})$ and its angular Fourier
transform satisfies
$$\int_{\mathbb{R}} |\hat{f}(x)|^2 |x|^{-s}\,dx \le C \int_{\mathbb{R}} |f(x)|^2 |x|^s\,dx.$$ -/
theorem pitt_fourier_inequality_of_mem_weightedL2H {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ C > 0, ∀ (f : ℝ → ℂ) (hfH : MemLp f 2 (measureH s))
      (hconv : Integrable (fun x : ℝ ↦ ‖f x‖ ^ 2 * |x| ^ s) volume),
      let fL2 := (memLp_volume_of_memLp_measureH_of_integrable hfH hconv).toLp f
      Integrable (fun x : ℝ ↦ ‖angularFourierEquiv fL2 x‖ ^ 2 * |x| ^ (-s)) volume ∧
        (∫ x : ℝ, ‖angularFourierEquiv fL2 x‖ ^ 2 * |x| ^ (-s)) ≤
          C * ∫ x : ℝ, ‖f x‖ ^ 2 * |x| ^ s := by
  obtain ⟨C, hCpos, hC⟩ := pitt_fourier_inequality_of_lp hs0 hs1
  refine ⟨C, hCpos, fun f hfH hconv ↦ ?_⟩
  let hf2 := memLp_volume_of_memLp_measureH_of_integrable hfH hconv
  have hae : (fun x : ℝ ↦ ‖(hf2.toLp f) x‖ ^ 2 * |x| ^ s) =ᵐ[volume]
      fun x : ℝ ↦ ‖f x‖ ^ 2 * |x| ^ s := by
    filter_upwards [hf2.coeFn_toLp] with x hx; rw [hx]
  obtain ⟨_, hint, hle⟩ := hC (hf2.toLp f) (hconv.congr hae.symm)
  rw [integral_congr_ae hae] at hle; exact ⟨hint, hle⟩

/-- **Pitt's weighted $L^2$ inequality for the classical angular Fourier integral** on
$L^1(\mathbb{R}) \cap L^2(\mathbb{R})$: for $0 < s < 1$, there exists $C > 0$ such that for all
$f \in L^1(\mathbb{R}) \cap L^2(\mathbb{R})$ with $\|f(x)\|^2 |x|^s$ integrable,
$$\int_{\mathbb{R}} |\mathcal{F}f(x)|^2 |x|^{-s}\,dx \le C \int_{\mathbb{R}} |f(x)|^2 |x|^s\,dx.$$
-/
theorem pitt_angularFourierIntegral_inequality {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ C > 0, ∀ {f : ℝ → ℂ}, Integrable f volume → MemLp f 2 volume →
      Integrable (fun x : ℝ ↦ ‖f x‖ ^ 2 * |x| ^ s) volume →
      Integrable (fun x : ℝ ↦ ‖angularFourierIntegral f x‖ ^ 2 * |x| ^ (-s)) volume ∧
        (∫ x : ℝ, ‖angularFourierIntegral f x‖ ^ 2 * |x| ^ (-s)) ≤
          C * ∫ x : ℝ, ‖f x‖ ^ 2 * |x| ^ s := by
  obtain ⟨C, hCpos, hC⟩ := pitt_fourier_inequality_of_lp hs0 hs1
  refine ⟨C, hCpos, fun {f} hf1 hf2 hconv ↦ ?_⟩
  have hae_rhs : (fun x : ℝ ↦ ‖(hf2.toLp f) x‖ ^ 2 * |x| ^ s) =ᵐ[volume]
      fun x : ℝ ↦ ‖f x‖ ^ 2 * |x| ^ s := by
    filter_upwards [hf2.coeFn_toLp] with x hx; rw [hx]
  have hae_lhs : (fun x : ℝ ↦ ‖angularFourierEquiv (hf2.toLp f) x‖ ^ 2 * |x| ^ (-s)) =ᵐ[volume]
      fun x : ℝ ↦ ‖angularFourierIntegral f x‖ ^ 2 * |x| ^ (-s) := by
    filter_upwards [coeFn_angularFourierEquiv_of_integrable hf1 hf2] with x hx; rw [hx]
  obtain ⟨_, hint, hle⟩ := hC (hf2.toLp f) (hconv.congr hae_rhs.symm)
  rw [integral_congr_ae hae_rhs, integral_congr_ae hae_lhs] at hle
  exact ⟨hint.congr hae_lhs, hle⟩

end Papers.arxiv_1901_06004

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

public import PaperLib.Analysis.CompletelyMonotone.Schoenberg
public import PaperLib.Analysis.PositiveDefinite.Aronszajn
public import PaperLib.Analysis.PositiveDefinite.KernelMeanEmbedding
public import PaperLib.Analysis.PositiveDefinite.StrictPosDef
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Topology.MetricSpace.NegativeType.Schoenberg
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic.Positivity
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.RpowLaplace
import TauCeti.Probability.Distributions.Cauchy.Basic

/-!
# Energy Distance, Negative-Type Spaces, Kernel Mean Embeddings, and Characteristic Kernels
Population energy-distance, negative-type semimetric, reproducing kernel Hilbert space (RKHS),
maximum mean discrepancy (MMD), and characteristic-kernel theory in Sections 4 and 6 of Marcos
Matabuena, *"Energy distance and kernel mean embedding for two sample survival test"*,
`arXiv:1901.00833v1`, proved in Lean under standard Lean axioms.

## Main declarations
- `alphaEnergyDist`, `energyDist`, `realAlphaEnergyDist`, `realEnergyDist`, `euclideanFinOneEquiv`,
  `alphaEnergyDist_map_linearIsometryEquiv`, `alphaEnergyDist_nonneg`,
  `alphaEnergyDist_eq_zero_iff`, `realAlphaEnergyDist_eq_zero_iff`, `alphaEnergyDist_two_eq`,
  `exists_continuous_posSupport_ne_and_realAlphaEnergyDist_two_eq_zero`.
- `IsNegTypeSemimetric`, `IsStrictlyCondNegDef`, `IsStrictlyCondNegDef.isConditionallyNegDef`,
  `isStrictlyCondNegDef_norm_sub_rpow`, `isNegTypeSemimetric_norm_sub_rpow`, `genEnergyDist`,
  `distKernel`, `posSemidef_distKernel_iff`, `AronszajnRKHS`,
  `dist_kerFun_aronszajnRKHS_distKernel_sq`, `exists_hilbert_feature_of_isNegTypeSemimetric`,
  `sqrt_triangle_of_isNegTypeSemimetric`.
- `mmdSq`, `mmd_aronszajnRKHS_sq_eq_mmdSq`, `genEnergyDist_eq_two_mul_mmdSq_distKernel`,
  `genEnergyDist_eq_two_mul_mmd_aronszajnRKHS_sq`.
- `IsCharacteristicKernel`, `gaussianKernel`, `laplacianKernel`, `realRationalQuadraticKernel`,
  `rationalQuadraticKernel`, `isCharacteristicKernel_gaussianKernel`,
  `isCharacteristicKernel_laplacianKernel`, `isCharacteristicKernel_realRationalQuadraticKernel`,
  `isCharacteristicKernel_rationalQuadraticKernel`.

## Source correspondence
From `document.tex` (`arXiv:1901.00833v1`, Section 4, lines 628--812,
and Section 6, line 1495):
- Equations (6)--(7), rotation invariance, $\alpha \in (0, 2)$ strictness, $\alpha = 2$ collapse
  (lines 634--663): `alphaEnergyDist`, `realAlphaEnergyDist`, `alphaEnergyDist_eq_zero_iff`,
  `alphaEnergyDist_two_eq`, `exists_continuous_posSupport_ne_and_realAlphaEnergyDist_two_eq_zero`.
- Equations (8)--(9) and negative-type Hilbert realization (lines 664--678): `IsNegTypeSemimetric`,
  `TauCeti.IsConditionallyNegDef`, `isStrictlyCondNegDef_norm_sub_rpow`,
  `exists_hilbert_feature_of_isNegTypeSemimetric`, `sqrt_triangle_of_isNegTypeSemimetric`.
- Moore--Aronszajn $H_K$, Equations (10)--(12), Berg--Christensen--Ressel / Sejdinovic equivalence
  (lines 684--752): `AronszajnRKHS`, `RKHS.meanEmbedding`, `RKHS.mmd`, `mmdSq`,
  `posSemidef_distKernel_iff`, `dist_kerFun_aronszajnRKHS_distKernel_sq`,
  `genEnergyDist_eq_two_mul_mmdSq_distKernel`.
- Table 2 characteristic kernels (lines 786--812) and Section 6 rational quadratic parameters
  (line 1495): `isCharacteristicKernel_gaussianKernel`, `isCharacteristicKernel_laplacianKernel`,
  `isCharacteristicKernel_realRationalQuadraticKernel`,
  `isCharacteristicKernel_rationalQuadraticKernel`.

## Formalization notes
None.
-/

public section

open MeasureTheory Filter Topology ComplexConjugate
open scoped RealInnerProductSpace ENNReal NNReal MatrixOrder

namespace Papers.arxiv_1901_00833

/-! ### 1. Population Euclidean $\alpha$-Energy Distance -/
/-- Population Euclidean $\alpha$-energy distance on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def alphaEnergyDist {d : ℕ} (α : ℝ) (P Q : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  2 * ∫ x, ∫ y, ‖x - y‖ ^ α ∂Q ∂P -
    ∫ x, ∫ x', ‖x - x'‖ ^ α ∂P ∂P - ∫ y, ∫ y', ‖y - y'‖ ^ α ∂Q ∂Q
lemma alphaEnergyDist_def {d : ℕ} (α : ℝ) (P Q : Measure (EuclideanSpace ℝ (Fin d))) :
    alphaEnergyDist α P Q =
      2 * ∫ x, ∫ y, ‖x - y‖ ^ α ∂Q ∂P - ∫ x, ∫ x', ‖x - x'‖ ^ α ∂P ∂P -
        ∫ y, ∫ y', ‖y - y'‖ ^ α ∂Q ∂Q := by rfl
@[simp, grind =] theorem alphaEnergyDist_self {d : ℕ} (α : ℝ) (P : Measure (EuclideanSpace ℝ (Fin
    d))) : alphaEnergyDist α P P = 0 := by
  rw [alphaEnergyDist_def]; ring
/-- Population Euclidean energy distance ($\alpha = 1$) on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def energyDist {d : ℕ} (P Q : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  alphaEnergyDist 1 P Q
lemma energyDist_def {d : ℕ} (P Q : Measure (EuclideanSpace ℝ (Fin d))) :
    energyDist P Q = alphaEnergyDist 1 P Q := by rfl
@[simp, grind =] theorem energyDist_self {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d))) :
    energyDist P P = 0 := alphaEnergyDist_self 1 P
/-- Explicit norm-integral expansion of `energyDist` ($\alpha = 1$). -/
theorem energyDist_eq_integrals {d : ℕ} (P Q : Measure (EuclideanSpace ℝ (Fin d))) :
    energyDist P Q = 2 * ∫ x, ∫ y, ‖x - y‖ ∂Q ∂P - ∫ x, ∫ x', ‖x - x'‖ ∂P ∂P -
      ∫ y, ∫ y', ‖y - y'‖ ∂Q ∂Q := by simp [energyDist_def, alphaEnergyDist_def]
/-- One-dimensional real $\alpha$-energy distance on `ℝ`. -/
noncomputable def realAlphaEnergyDist (α : ℝ) (P Q : Measure ℝ) : ℝ :=
  2 * ∫ x, ∫ y, |x - y| ^ α ∂Q ∂P - ∫ x, ∫ x', |x - x'| ^ α ∂P ∂P - ∫ y, ∫ y', |y - y'| ^ α ∂Q ∂Q
lemma realAlphaEnergyDist_def (α : ℝ) (P Q : Measure ℝ) :
    realAlphaEnergyDist α P Q = 2 * ∫ x, ∫ y, |x - y| ^ α ∂Q ∂P -
      ∫ x, ∫ x', |x - x'| ^ α ∂P ∂P - ∫ y, ∫ y', |y - y'| ^ α ∂Q ∂Q := by rfl
@[simp, grind =] theorem realAlphaEnergyDist_self (α : ℝ) (P : Measure ℝ) :
    realAlphaEnergyDist α P P = 0 := by rw [realAlphaEnergyDist_def]; ring
/-- One-dimensional real energy distance ($\alpha = 1$) on `ℝ`. -/
noncomputable def realEnergyDist (P Q : Measure ℝ) : ℝ := realAlphaEnergyDist 1 P Q
lemma realEnergyDist_def (P Q : Measure ℝ) :
    realEnergyDist P Q = realAlphaEnergyDist 1 P Q := by rfl
@[simp, grind =] theorem realEnergyDist_self (P : Measure ℝ) : realEnergyDist P P = 0 :=
  realAlphaEnergyDist_self 1 P
/-- Canonical linear isometric equivalence `EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ`. -/
noncomputable def euclideanFinOneEquiv : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun x := x.ofLp 0
  invFun r := WithLp.toLp 2 (fun _ ↦ r)
  left_inv x := by ext i; fin_cases i; rfl
  right_inv _ := by rfl
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl
  norm_map' x := by
    change |x.ofLp 0| = ‖x‖
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
@[simp, grind =] lemma euclideanFinOneEquiv_apply (x : EuclideanSpace ℝ (Fin 1)) :
    euclideanFinOneEquiv x = EuclideanSpace.equiv (Fin 1) ℝ x 0 := by rfl
@[simp, grind =] lemma euclideanFinOneEquiv_symm_apply (r : ℝ) (i : Fin 1) :
    euclideanFinOneEquiv.symm r i = r := by rfl
/-- Exact 1D bridge from `alphaEnergyDist` on `Fin 1` to `realAlphaEnergyDist`. -/
theorem alphaEnergyDist_fin_one_eq_realAlphaEnergyDist (α : ℝ) (P Q : Measure (EuclideanSpace ℝ (Fin
    1))) : alphaEnergyDist α P Q = realAlphaEnergyDist α (P.map (fun x ↦ EuclideanSpace.equiv (Fin
    1) ℝ x 0)) (Q.map (fun x ↦ EuclideanSpace.equiv (Fin 1) ℝ x 0)) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ EuclideanSpace.equiv (Fin 1) ℝ x 0) =
      ⇑euclideanFinOneEquiv := by rfl
  have hm := euclideanFinOneEquiv.isometry.isClosedEmbedding.measurableEmbedding
  have hp : ∀ μ ν : Measure (EuclideanSpace ℝ (Fin 1)),
      (∫ x, ∫ y, |x - y| ^ α ∂(ν.map euclideanFinOneEquiv) ∂(μ.map euclideanFinOneEquiv)) =
        ∫ x, ∫ y, ‖x - y‖ ^ α ∂ν ∂μ := fun μ ν ↦ by
    rw [hm.integral_map]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
    rw [hm.integral_map]; exact integral_congr_ae (ae_of_all _ fun y ↦ by
      dsimp only; rw [← Real.norm_eq_abs, ← map_sub, euclideanFinOneEquiv.norm_map])
  rw [heq, alphaEnergyDist_def, realAlphaEnergyDist_def, hp P Q, hp P P, hp Q Q]
/-- Converse 1D bridge from `realAlphaEnergyDist` on `ℝ` to `alphaEnergyDist` on `Fin 1`. -/
theorem realAlphaEnergyDist_eq_alphaEnergyDist_fin_one (α : ℝ) (P Q : Measure ℝ) :
    realAlphaEnergyDist α P Q = alphaEnergyDist α (P.map euclideanFinOneEquiv.symm) (Q.map
    euclideanFinOneEquiv.symm) := by
  have hmap : ∀ μ : Measure ℝ,
      (μ.map euclideanFinOneEquiv.symm).map (fun x ↦ EuclideanSpace.equiv (Fin 1) ℝ x 0) = μ :=
    fun μ ↦ by
      change (μ.map euclideanFinOneEquiv.symm).map euclideanFinOneEquiv = μ
      rw [Measure.map_map euclideanFinOneEquiv.continuous.measurable
        euclideanFinOneEquiv.symm.continuous.measurable]; simp
  rw [alphaEnergyDist_fin_one_eq_realAlphaEnergyDist, hmap P, hmap Q]
private lemma map_finOneSymm_props {α : ℝ} {P : Measure ℝ} [IsProbabilityMeasure P] (hP : Integrable
    (fun x : ℝ ↦ |x| ^ α) P) : IsProbabilityMeasure (P.map euclideanFinOneEquiv.symm) ∧ Integrable
    (fun z ↦ ‖z‖ ^ α) (P.map euclideanFinOneEquiv.symm) ∧ (P.map euclideanFinOneEquiv.symm).map
    euclideanFinOneEquiv = P := by
  let e := euclideanFinOneEquiv.symm
  refine ⟨(Measure.isProbabilityMeasure_map_iff e.continuous.measurable.aemeasurable).mpr
    inferInstance, e.isometry.isClosedEmbedding.measurableEmbedding.integrable_map_iff.mpr
      (hP.congr (ae_of_all _ fun _ ↦ by
        dsimp only [Function.comp_def]; rw [e.norm_map, Real.norm_eq_abs])), ?_⟩
  rw [Measure.map_map euclideanFinOneEquiv.continuous.measurable e.continuous.measurable]; simp [e]
private lemma rpow_add_le_mul_rpow_add {a b α : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hα : 0 < α) : (a + b)
    ^ α ≤ 2 ^ α * (a ^ α + b ^ α) := by
  have hmax : a + b ≤ 2 * max a b := by
    rcases le_total a b with h | h <;> [rw [max_eq_right h]; rw [max_eq_left h]] <;> linarith
  refine (Real.rpow_le_rpow (add_nonneg ha hb) hmax hα.le).trans ?_
  rw [Real.mul_rpow zero_le_two (ha.trans (le_max_left a b))]
  exact mul_le_mul_of_nonneg_left (by
    rcases le_total a b with h | h <;> [rw [max_eq_right h]; rw [max_eq_left h]] <;>
      linarith [Real.rpow_nonneg ha α, Real.rpow_nonneg hb α]) (Real.rpow_nonneg zero_le_two α)
/-- Under finite $\alpha$-moments (`0 < α`) for probability measures `P` and `Q`, the pairwise
kernel `(x, y) ↦ ‖x - y‖ ^ α` is integrable on `P.prod Q`. -/
theorem integrable_norm_sub_rpow_prod {d : ℕ} {α : ℝ} (hα : 0 < α) {P Q : Measure (EuclideanSpace ℝ
    (Fin d))} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hP : Integrable (fun x ↦ ‖x‖ ^ α)
    P) (hQ : Integrable (fun y ↦ ‖y‖ ^ α) Q) : Integrable (fun p : EuclideanSpace ℝ (Fin d) ×
    EuclideanSpace ℝ (Fin d) ↦ ‖p.1 - p.2‖ ^ α) (P.prod Q) := by
  have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖p.1 - p.2‖ ^ α) :=
    (Real.continuous_rpow_const hα.le).comp
      (continuous_norm.comp (continuous_fst.sub continuous_snd))
  refine (((hP.comp_fst Q).add (hQ.comp_snd P)).const_mul (2 ^ α)).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) α)]
  exact (Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le p.1 p.2) hα.le).trans
    (rpow_add_le_mul_rpow_add (norm_nonneg p.1) (norm_nonneg p.2) hα)
/-- Symmetry of `alphaEnergyDist` for probability measures with finite $\alpha$-moments. -/
theorem alphaEnergyDist_symm {d : ℕ} {α : ℝ} (hα : 0 < α) {P Q : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hP : Integrable (fun x ↦ ‖x‖ ^ α) P) (hQ :
    Integrable (fun y ↦ ‖y‖ ^ α) Q) : alphaEnergyDist α P Q = alphaEnergyDist α Q P := by
  have hPQ := integrable_norm_sub_rpow_prod hα hP hQ
  have hswap : (∫ x, ∫ y, ‖x - y‖ ^ α ∂Q ∂P) = ∫ y, ∫ x, ‖y - x‖ ^ α ∂P ∂Q := by
    rw [← integral_prod _ hPQ, integral_prod_symm _ hPQ]; exact integral_congr_ae (ae_of_all _
      fun _ ↦ integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; rw [norm_sub_rev]))
  rw [alphaEnergyDist_def, alphaEnergyDist_def, hswap]; ring
/-- Invariance of `alphaEnergyDist` under any Euclidean isometry `f`. -/
theorem alphaEnergyDist_map_isometry {d₁ d₂ : ℕ} (α : ℝ) {f : EuclideanSpace ℝ (Fin d₁) →
    EuclideanSpace ℝ (Fin d₂)} (hf : Isometry f) (P Q : Measure (EuclideanSpace ℝ (Fin d₁))) :
    alphaEnergyDist α (P.map f) (Q.map f) = alphaEnergyDist α P Q := by
  have hm := hf.isClosedEmbedding.measurableEmbedding
  have hp : ∀ μ ν : Measure (EuclideanSpace ℝ (Fin d₁)),
      (∫ x, ∫ y, ‖x - y‖ ^ α ∂(ν.map f) ∂(μ.map f)) = ∫ x, ∫ y, ‖x - y‖ ^ α ∂ν ∂μ := fun μ ν ↦ by
    rw [hm.integral_map]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
    rw [hm.integral_map]; exact integral_congr_ae (ae_of_all _ fun y ↦ by
      dsimp only; rw [show ‖f x - f y‖ = ‖x - y‖ by simpa only [dist_eq_norm] using hf.dist_eq x y])
  rw [alphaEnergyDist_def, alphaEnergyDist_def, hp P Q, hp P P, hp Q Q]
/-- Invariance of `alphaEnergyDist` under any isometric equivalence of `EuclideanSpace ℝ (Fin d)`.
-/
@[simp] theorem alphaEnergyDist_map_isometryEquiv {d : ℕ} (α : ℝ)
    (f : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d))
    (P Q : Measure (EuclideanSpace ℝ (Fin d))) :
    alphaEnergyDist α (P.map f) (Q.map f) = alphaEnergyDist α P Q :=
  alphaEnergyDist_map_isometry α f.isometry P Q
/-- Rotation invariance of `alphaEnergyDist` under any linear isometric equivalence. -/
@[simp] theorem alphaEnergyDist_map_linearIsometryEquiv {d : ℕ} (α : ℝ)
    (f : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (P Q : Measure (EuclideanSpace ℝ (Fin d))) :
    alphaEnergyDist α (P.map f) (Q.map f) = alphaEnergyDist α P Q :=
  alphaEnergyDist_map_isometry α f.isometry P Q
private lemma integrable_id_of_integrable_norm_sq {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {P : Measure E}
    [IsProbabilityMeasure P] (hP : Integrable (fun x ↦ ‖x‖ ^ 2) P) : Integrable (fun x : E ↦ x) P :=
    by
  refine ((integrable_const (1 : ℝ)).add hP).mono' aestronglyMeasurable_id (ae_of_all _ fun x ↦ ?_)
  simp only [Pi.add_apply]; nlinarith [sq_nonneg (‖x‖ - 1), norm_nonneg x]
private lemma integral_norm_sub_sq_prob {d : ℕ} {P Q : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hP : Integrable (fun x ↦ ‖x‖ ^ 2) P) (hQ :
    Integrable (fun y ↦ ‖y‖ ^ 2) Q) : (∫ x, ∫ y, ‖x - y‖ ^ (2 : ℝ) ∂Q ∂P) = (∫ x, ‖x‖ ^ 2 ∂P) - 2 *
    ⟪∫ x, x ∂P, ∫ y, y ∂Q⟫ + (∫ y, ‖y‖ ^ 2 ∂Q) := by
  have hPid := integrable_id_of_integrable_norm_sq hP
  have hQid := integrable_id_of_integrable_norm_sq hQ
  have hinner : ∀ x : EuclideanSpace ℝ (Fin d),
      (∫ y, ‖x - y‖ ^ (2 : ℝ) ∂Q) = ‖x‖ ^ 2 - 2 * ⟪x, ∫ y, y ∂Q⟫ + ∫ y, ‖y‖ ^ 2 ∂Q := fun x ↦ by
    have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖x - y‖ ^ (2 : ℝ)) =
        fun y ↦ (‖x‖ ^ 2 - 2 * ⟪x, y⟫) + ‖y‖ ^ 2 := funext fun _ ↦ by
      rw [Real.rpow_two, norm_sub_sq_real]
    have hlinQ : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ 2 * ⟪x, y⟫) Q :=
      ((innerSL ℝ x).integrable_comp hQid).const_mul 2
    have hint1 : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2 - 2 * ⟪x, y⟫) Q :=
      (integrable_const (‖x‖ ^ 2)).sub hlinQ
    have hxQ : (∫ y, ⟪x, y⟫ ∂Q) = ⟪x, ∫ y, y ∂Q⟫ := (innerSL ℝ x).integral_comp_comm hQid
    rw [hfun, integral_add hint1 hQ, integral_sub (integrable_const _) hlinQ, integral_const,
      probReal_univ, one_smul, integral_const_mul, hxQ]
  simp_rw [hinner]; let mQ : EuclideanSpace ℝ (Fin d) := ∫ y, y ∂Q
  have hlinP : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x, mQ⟫) P :=
    ((innerSL ℝ mQ).integrable_comp hPid).congr (ae_of_all _ fun x ↦ real_inner_comm x mQ)
  have hsubP : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2 - 2 * ⟪x, mQ⟫) P :=
    hP.sub (hlinP.const_mul 2)
  change (∫ x, (‖x‖ ^ 2 - 2 * ⟪x, mQ⟫) + ∫ y, ‖y‖ ^ 2 ∂Q ∂P) =
    (∫ y, ‖y‖ ^ 2 ∂P) - 2 * ⟪∫ y, y ∂P, mQ⟫ + ∫ y, ‖y‖ ^ 2 ∂Q
  rw [integral_add hsubP (integrable_const _), integral_const, probReal_univ, one_smul,
    integral_sub hP (hlinP.const_mul 2), integral_const_mul,
    (integral_congr_ae (ae_of_all _ fun x ↦ real_inner_comm mQ x)).trans
      (((innerSL ℝ mQ).integral_comp_comm hPid).trans (real_inner_comm (∫ x, x ∂P) mQ))]
/-- Mean-difference identity `alphaEnergyDist 2 P Q = 2 * ‖∫ x, x ∂P - ∫ y, y ∂Q‖ ^ 2`. -/
theorem alphaEnergyDist_two_eq {d : ℕ} {P Q : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hP : Integrable (fun x ↦ ‖x‖ ^ 2) P) (hQ :
    Integrable (fun y ↦ ‖y‖ ^ 2) Q) : alphaEnergyDist 2 P Q = 2 * ‖∫ x, x ∂P - ∫ y, y ∂Q‖ ^ 2 := by
  rw [alphaEnergyDist_def, integral_norm_sub_sq_prob hP hQ, integral_norm_sub_sq_prob hP hP,
    integral_norm_sub_sq_prob hQ hQ, norm_sub_sq_real, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]; ring
/-- Nonnegativity of `alphaEnergyDist 2 P Q` under finite second moments. -/
theorem alphaEnergyDist_two_nonneg {d : ℕ} {P Q : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hP : Integrable (fun x ↦ ‖x‖ ^ 2) P)
    (hQ : Integrable (fun y ↦ ‖y‖ ^ 2) Q) : 0 ≤ alphaEnergyDist 2 P Q := by
  rw [alphaEnergyDist_two_eq hP hQ]; positivity
/-- At $\alpha = 2$, `alphaEnergyDist 2 P Q = 0` characterizes equality of means. -/
theorem alphaEnergyDist_two_eq_zero_iff {d : ℕ} {P Q : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hP : Integrable (fun x ↦ ‖x‖ ^ 2) P) (hQ :
    Integrable (fun y ↦ ‖y‖ ^ 2) Q) : alphaEnergyDist 2 P Q = 0 ↔ ∫ x, x ∂P = ∫ y, y ∂Q := by
  rw [alphaEnergyDist_two_eq hP hQ, mul_eq_zero, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]; simp
/-- Concrete witness for `d ≥ 1` (`[NeZero d]`): `stdGaussian` and `Measure.dirac 0` are distinct
probability measures with finite second moments and `alphaEnergyDist 2 P Q = 0`. -/
theorem exists_ne_and_alphaEnergyDist_two_eq_zero (d : ℕ) [NeZero d] : ∃ P Q : Measure
    (EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ Integrable (fun x
    ↦ ‖x‖ ^ 2) P ∧ Integrable (fun y ↦ ‖y‖ ^ 2) Q ∧ P ≠ Q ∧ alphaEnergyDist 2 P Q = 0 := by
  let P := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))
  let hP2 : Integrable (fun x ↦ ‖x‖ ^ 2) P :=
    (ProbabilityTheory.IsGaussian.memLp_two_id (μ := P)).integrable_norm_pow two_ne_zero
  let hQ2 : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) (Measure.dirac 0) :=
    integrable_dirac (by simp)
  refine ⟨P, Measure.dirac 0, inferInstance, inferInstance, hP2, hQ2, fun hPQ ↦ ?_, ?_⟩
  · let v : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1
    have hchar := congrFun (congrArg MeasureTheory.charFun hPQ) v
    rw [ProbabilityTheory.charFun_stdGaussian, charFun_dirac, show ‖v‖ = 1 by simp [v]] at hchar
    simp only [inner_zero_left, Complex.ofReal_zero, Complex.ofReal_one, zero_mul,
      Complex.exp_zero] at hchar
    rw [show (-(1 : ℂ) ^ 2 / 2) = ((-1 / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp,
      ← Complex.ofReal_one, Complex.ofReal_inj] at hchar
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 / 2 : ℝ) < 0)]
  · rw [alphaEnergyDist_two_eq_zero_iff hP2 hQ2, ProbabilityTheory.integral_id_stdGaussian,
      integral_dirac]
/-- 1D mean-difference identity `realAlphaEnergyDist 2 P Q = 2 * (∫ x, x ∂P - ∫ y, y ∂Q) ^ 2`. -/
theorem realAlphaEnergyDist_two_eq {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure
    Q] (hP : Integrable (fun x ↦ |x| ^ 2) P) (hQ : Integrable (fun y ↦ |y| ^ 2) Q) :
    realAlphaEnergyDist 2 P Q = 2 * (∫ x, x ∂P - ∫ y, y ∂Q) ^ 2 := by
  let e := euclideanFinOneEquiv.symm
  obtain ⟨_, hP2, _⟩ := map_finOneSymm_props (α := 2) (by simpa using hP)
  obtain ⟨_, hQ2, _⟩ := map_finOneSymm_props (α := 2) (by simpa using hQ)
  have hmean : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      Integrable (fun x : ℝ ↦ |x| ^ 2) μ → ∫ z, z ∂(μ.map e) = e (∫ x, x ∂μ) := fun μ _ hμ ↦ by
    rw [e.isometry.isClosedEmbedding.measurableEmbedding.integral_map]
    exact e.toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm
      (integrable_id_of_integrable_norm_sq (by simpa only [Real.norm_eq_abs] using hμ))
  rw [realAlphaEnergyDist_eq_alphaEnergyDist_fin_one,
    alphaEnergyDist_two_eq (by simpa using hP2) (by simpa using hQ2), hmean P hP, hmean Q hQ,
    ← map_sub, e.norm_map, Real.norm_eq_abs, sq_abs]
/-- Nonnegativity of `realAlphaEnergyDist 2 P Q` under finite second moments on `ℝ`. -/
theorem realAlphaEnergyDist_two_nonneg {P Q : Measure ℝ} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hP : Integrable (fun x ↦ |x| ^ 2) P) (hQ : Integrable (fun y ↦ |y| ^
    2) Q) : 0 ≤ realAlphaEnergyDist 2 P Q := by rw [realAlphaEnergyDist_two_eq hP hQ]; positivity
/-- At $\alpha = 2$ on `ℝ`, `realAlphaEnergyDist 2 P Q = 0` characterizes equality of means. -/
theorem realAlphaEnergyDist_two_eq_zero_iff {P Q : Measure ℝ} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hP : Integrable (fun x ↦ |x| ^ 2) P) (hQ : Integrable (fun y ↦ |y| ^
    2) Q) : realAlphaEnergyDist 2 P Q = 0 ↔ ∫ x, x ∂P = ∫ y, y ∂Q := by
  rw [realAlphaEnergyDist_two_eq hP hQ, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero]; simp
private noncomputable def unifIooMeasure (a b : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (b - a))⁻¹ • volume.restrict (Set.Ioo a b)
private lemma unifIooMeasure_props {a b : ℝ} (ha : 0 < a) (hab : a < b) : IsProbabilityMeasure
    (unifIooMeasure a b) ∧ NullSingletonClass (unifIooMeasure a b) ∧ unifIooMeasure a b (Set.Iic 0)
    = 0 ∧ Integrable (fun x : ℝ ↦ |x| ^ 2) (unifIooMeasure a b) ∧ ∫ x, x ∂(unifIooMeasure a b) = (a
    + b) / 2 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hprob : IsProbabilityMeasure (unifIooMeasure a b) := ⟨by
    rw [unifIooMeasure, smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Ioo]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hba).ne' ENNReal.ofReal_ne_top⟩
  have hsupp : unifIooMeasure a b (Set.Iic 0) = 0 := by
    have hempty : Set.Iic (0 : ℝ) ∩ Set.Ioo a b = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨hy, ha', _⟩ ↦ by linarith [Set.mem_Iic.mp hy]
    rw [unifIooMeasure, smul_apply, Measure.restrict_apply measurableSet_Iic, hempty,
      measure_empty, smul_zero]
  have hae : ∀ᵐ x ∂(unifIooMeasure a b), x ∈ Set.Ioo a b := by
    rw [ae_iff]
    change ((ENNReal.ofReal (b - a))⁻¹ • volume.restrict (Set.Ioo a b)) (Set.Ioo a b)ᶜ = 0
    rw [smul_apply, Measure.restrict_apply measurableSet_Ioo.compl, Set.compl_inter_self,
      measure_empty, smul_zero]
  have hint2 : Integrable (fun x : ℝ ↦ |x| ^ 2) (unifIooMeasure a b) :=
    Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) (b ^ 2) (hae.mono fun x hx ↦
      by rw [Real.norm_of_nonneg (sq_nonneg _), sq_abs]; nlinarith [hx.1, hx.2, ha])
  have hIS : ∫ x in Set.Ioo a b, x = (b ^ 2 - a ^ 2) / 2 := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ ↦ x ^ 2 / 2)
      (fun x _ ↦ by simpa using (hasDerivAt_pow 2 x).div_const 2)
      (continuous_id.intervalIntegrable a b)).trans (by ring)
  refine ⟨hprob, ⟨fun _ ↦ by simp [unifIooMeasure]⟩, hsupp, hint2, ?_⟩
  rw [unifIooMeasure, integral_smul_measure, hIS, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hba.le, smul_eq_mul]; field_simp [hba.ne']; ring
/-- Positive-support atomless non-identifiability witness on `ℝ` at $\alpha = 2$: `Uniform(1, 3)`
and `Uniform(1/2, 7/2)` are distinct continuous laws on `(0, ∞)` with `realAlphaEnergyDist = 0`. -/
theorem exists_continuous_posSupport_ne_and_realAlphaEnergyDist_two_eq_zero : ∃ P Q : Measure ℝ,
    IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ NullSingletonClass P ∧ NullSingletonClass Q ∧
    P (Set.Iic 0) = 0 ∧ Q (Set.Iic 0) = 0 ∧ Integrable (fun x ↦ |x| ^ 2) P ∧ Integrable (fun y ↦ |y|
    ^ 2) Q ∧ P ≠ Q ∧ realAlphaEnergyDist 2 P Q = 0 := by
  obtain ⟨hP_p, hP_n, hP_s, hP_i, hP_m⟩ :=
    unifIooMeasure_props (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 3)
  obtain ⟨hQ_p, hQ_n, hQ_s, hQ_i, hQ_m⟩ :=
    unifIooMeasure_props (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 7 / 2)
  refine ⟨_, _, hP_p, hQ_p, hP_n, hQ_n, hP_s, hQ_s, hP_i, hQ_i, fun hPQ ↦ ?_, ?_⟩
  · have hempty : Set.Ioo (1 / 2 : ℝ) 1 ∩ Set.Ioo 1 3 = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨h1, h2⟩ ↦ by linarith [h1.2, h2.1]
    have hsub : Set.Ioo (1 / 2 : ℝ) 1 ∩ Set.Ioo (1 / 2) (7 / 2) = Set.Ioo (1 / 2) 1 :=
      Set.inter_eq_left.mpr fun _ hy ↦ ⟨hy.1, by linarith [hy.2]⟩
    have hP0 : unifIooMeasure 1 3 (Set.Ioo (1 / 2) 1) = 0 := by
      rw [unifIooMeasure, smul_apply, Measure.restrict_apply measurableSet_Ioo, hempty,
        measure_empty, smul_zero]
    have hQpos : unifIooMeasure (1 / 2) (7 / 2) (Set.Ioo (1 / 2) 1) ≠ 0 := by
      rw [unifIooMeasure, smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Ioo, hsub,
        Real.volume_Ioo]
      exact mul_ne_zero (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
        (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
    exact hQpos (hPQ ▸ hP0)
  · rw [realAlphaEnergyDist_two_eq_zero_iff hP_i hQ_i, hP_m, hQ_m]; norm_num

/-! ### 2. Negative-Type Spaces, Berg--Christensen--Ressel, RKHS, MMD & Sejdinovic Equivalence -/
/-- A negative-type semimetric vanishes on the diagonal, is nonnegative, and is conditionally
negative definite. -/
def IsNegTypeSemimetric {V : Type*} (ρ : V → V → ℝ) : Prop :=
  (∀ x, ρ x x = 0) ∧ (∀ x y, 0 ≤ ρ x y) ∧ TauCeti.IsConditionallyNegDef ρ
@[simp, grind =] theorem isNegTypeSemimetric_iff {V : Type*} {ρ : V → V → ℝ} :
    IsNegTypeSemimetric ρ ↔
      (∀ x, ρ x x = 0) ∧ (∀ x y, 0 ≤ ρ x y) ∧ TauCeti.IsConditionallyNegDef ρ := by rfl
/-- Strict conditional negative definiteness on injective finite tuples with nonzero zero-sum
weights. -/
def IsStrictlyCondNegDef {V : Type*} (ρ : V → V → ℝ) : Prop :=
  (∀ x y, ρ x y = ρ y x) ∧ ∀ (n : ℕ) (x : Fin n → V), Function.Injective x →
    ∀ c : Fin n → ℝ, c ≠ 0 → ∑ i, c i = 0 → ∑ i, ∑ j, c i * c j * ρ (x i) (x j) < 0
@[simp, grind =] theorem isStrictlyCondNegDef_iff {V : Type*} {ρ : V → V → ℝ} :
    IsStrictlyCondNegDef ρ ↔
      (∀ x y, ρ x y = ρ y x) ∧ ∀ (n : ℕ) (x : Fin n → V), Function.Injective x →
        ∀ c : Fin n → ℝ, c ≠ 0 → ∑ i, c i = 0 → ∑ i, ∑ j, c i * c j * ρ (x i) (x j) < 0 := by rfl
private lemma sum_fiberwise_quad {ι V : Type*} [DecidableEq V] (s : Finset ι) (x : ι → V) (c : ι →
    ℝ) (ρ : V → V → ℝ) : ∑ i ∈ s, ∑ j ∈ s, c i * c j * ρ (x i) (x j) = ∑ y ∈ s.image x, ∑ z ∈
    s.image x, (∑ i ∈ s with x i = y, c i) * (∑ j ∈ s with x j = z, c j) * ρ y z := by
  have h1 : ∀ i ∈ s, ∑ j ∈ s, c i * c j * ρ (x i) (x j) =
      ∑ z ∈ s.image x, c i * (∑ j ∈ s with x j = z, c j) * ρ (x i) z := fun i _ ↦ by
    rw [← Finset.sum_fiberwise_of_maps_to (g := x) (fun j hj ↦ Finset.mem_image_of_mem x hj)]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]]
    simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_congr rfl h1,
    ← Finset.sum_fiberwise_of_maps_to (g := x) (fun i hi ↦ Finset.mem_image_of_mem x hi)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]]
  simp only [Finset.sum_mul, mul_assoc]
/-- Every strictly conditionally negative-definite function is conditionally negative definite. -/
theorem IsStrictlyCondNegDef.isConditionallyNegDef {V : Type*} {ρ : V → V → ℝ}
    (hρ : IsStrictlyCondNegDef ρ) : TauCeti.IsConditionallyNegDef ρ := by
  classical
  refine TauCeti.isConditionallyNegDef_iff.mpr ⟨hρ.1, fun n x c hc ↦ ?_⟩
  let S : Finset V := Finset.univ.image x; let m : ℕ := Fintype.card S
  let e : Fin m ≃ S := (Fintype.equivFin S).symm; let y : Fin m → V := fun k ↦ (e k).1
  let w : Fin m → ℝ := fun k ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ x i = y k), c i
  have hy : Function.Injective y := fun k₁ k₂ hk ↦ e.injective (Subtype.ext hk)
  have hw_sum : ∑ k, w k = 0 := by
    have he : ∑ k : Fin m, w k = ∑ u ∈ S, (∑ i ∈ Finset.univ.filter (fun i ↦ x i = u), c i) := by
      rw [← Finset.sum_coe_sort S]
      exact e.sum_comp fun u : S ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ x i = u.1), c i
    rw [he, Finset.sum_fiberwise_of_maps_to
      (fun i _ ↦ Finset.mem_image_of_mem x (Finset.mem_univ i)) c, hc]
  have hgroup : ∑ i : Fin n, ∑ j : Fin n, c i * c j * ρ (x i) (x j) =
      ∑ k, ∑ l, w k * w l * ρ (y k) (y l) := by
    rw [sum_fiberwise_quad Finset.univ x c ρ, ← Finset.sum_coe_sort S]
    refine (e.sum_comp (fun u : S ↦ ∑ z ∈ S,
      (∑ i ∈ Finset.univ.filter (fun i ↦ x i = u.1), c i) *
      (∑ j ∈ Finset.univ.filter (fun j ↦ x j = z), c j) * ρ u.1 z)).symm.trans ?_
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.sum_coe_sort S]; exact (e.sum_comp _).symm
  rw [hgroup]
  by_cases hw0 : w = 0
  · simp [hw0]
  · exact (hρ.2 m y hy w hw0 hw_sum).le
/-- Generalized population energy distance on a measurable space `(V, ρ)`. -/
noncomputable def genEnergyDist {V : Type*} [MeasurableSpace V] (ρ : V → V → ℝ)
    (P Q : Measure V) : ℝ :=
  2 * ∫ x, ∫ y, ρ x y ∂Q ∂P - ∫ x, ∫ x', ρ x x' ∂P ∂P - ∫ y, ∫ y', ρ y y' ∂Q ∂Q
lemma genEnergyDist_def {V : Type*} [MeasurableSpace V] (ρ : V → V → ℝ) (P Q : Measure V) :
    genEnergyDist ρ P Q =
      2 * ∫ x, ∫ y, ρ x y ∂Q ∂P - ∫ x, ∫ x', ρ x x' ∂P ∂P - ∫ y, ∫ y', ρ y y' ∂Q ∂Q := by rfl
@[simp, grind =] theorem genEnergyDist_self {V : Type*} [MeasurableSpace V] (ρ : V → V → ℝ)
    (P : Measure V) : genEnergyDist ρ P P = 0 := by rw [genEnergyDist_def]; ring
theorem alphaEnergyDist_eq_genEnergyDist {d : ℕ} (α : ℝ)
    (P Q : Measure (EuclideanSpace ℝ (Fin d))) :
    alphaEnergyDist α P Q = genEnergyDist (fun x y ↦ ‖x - y‖ ^ α) P Q := by rfl
theorem realAlphaEnergyDist_eq_genEnergyDist (α : ℝ) (P Q : Measure ℝ) :
    realAlphaEnergyDist α P Q = genEnergyDist (fun x y ↦ |x - y| ^ α) P Q := by rfl
/-- Distance-induced kernel $K_{x_0}(x, y) = \frac{1}{2}(\rho(x, x_0) + \rho(y, x_0) - \rho(x, y))$.
-/
noncomputable def distKernel {V : Type*} (ρ : V → V → ℝ) (x₀ x y : V) : ℝ :=
  (1 / 2) * (ρ x x₀ + ρ y x₀ - ρ x y)
lemma distKernel_def {V : Type*} (ρ : V → V → ℝ) (x₀ x y : V) :
    distKernel ρ x₀ x y = (1 / 2) * (ρ x x₀ + ρ y x₀ - ρ x y) := by rfl
theorem distKernel_symm {V : Type*} {ρ : V → V → ℝ} (hsymm : ∀ x y, ρ x y = ρ y x) (x₀ x y : V) :
    distKernel ρ x₀ x y = distKernel ρ x₀ y x := by
  rw [distKernel_def, distKernel_def, hsymm x y]; ring
/-- Recovery of `ρ x y` from the distance-induced kernel when `ρ` vanishes on the diagonal. -/
theorem distKernel_diag_sub_eq {V : Type*} {ρ : V → V → ℝ} (hdiag : ∀ x, ρ x x = 0) (x₀ x y : V) :
    distKernel ρ x₀ x x + distKernel ρ x₀ y y - 2 * distKernel ρ x₀ x y = ρ x y := by
  rw [distKernel_def, distKernel_def, distKernel_def, hdiag x, hdiag y]; ring
/-- **Berg--Christensen--Ressel equivalence**: for symmetric `ρ : V → V → ℝ` vanishing on the
diagonal, `distKernel ρ x₀` is positive semidefinite if and only if `ρ` is conditionally negative
definite. -/
theorem posSemidef_distKernel_iff.{u} {V : Type u} {ρ : V → V → ℝ} (hdiag : ∀ x, ρ x x = 0) (hsymm :
    ∀ x y, ρ x y = ρ y x) (x₀ : V) :
    Matrix.PosSemidef (distKernel ρ x₀) ↔ TauCeti.IsConditionallyNegDef ρ := by
  have hexp₂ : ∀ {ι : Type} [Fintype ι] (v : ι → V) (c : ι → ℝ),
      2 * (∑ i : ι, ∑ j : ι, star (c i) * distKernel ρ x₀ (v i) (v j) * c j) =
        2 * (∑ i : ι, c i) * (∑ i : ι, c i * ρ (v i) x₀) -
          ∑ i : ι, ∑ j : ι, c i * c j * ρ (v i) (v j) := fun {ι} _ v c ↦ by
    have ha : (∑ j : ι, c j) * (∑ i : ι, c i * ρ (v i) x₀) =
        ∑ i : ι, ∑ j : ι, c j * c i * ρ (v i) x₀ := by
      rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hb : (∑ i : ι, c i) * (∑ j : ι, c j * ρ (v j) x₀) =
        ∑ i : ι, ∑ j : ι, c i * c j * ρ (v j) x₀ := by
      rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have htwo : 2 * (∑ i : ι, c i) * (∑ i : ι, c i * ρ (v i) x₀) =
        (∑ i : ι, ∑ j : ι, c j * c i * ρ (v i) x₀) +
          ∑ i : ι, ∑ j : ι, c i * c j * ρ (v j) x₀ := by linarith [ha, hb]
    rw [htwo]; simp only [star_trivial, distKernel_def, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [TauCeti.posSemidef_iff_finite_sum.{0, u, 0}, TauCeti.isConditionallyNegDef_iff]
  refine ⟨fun ⟨_, hpsd⟩ ↦ ⟨hsymm, fun n x c hc ↦ ?_⟩,
    fun hcnd ↦ ⟨fun a b ↦ by simp [distKernel_symm hsymm x₀ a b], fun {ι : Type} _ v c ↦ ?_⟩⟩
  · linarith [hpsd x c, hexp₂ x c, show 2 * (∑ i, c i) * (∑ i, c i * ρ (x i) x₀) = 0 by
      rw [hc, mul_zero, zero_mul]]
  · let S : ℝ := ∑ i : ι, c i; let v' : Option ι → V := fun o ↦ o.elim x₀ v
    let c' : Option ι → ℝ := fun o ↦ o.elim (-S) c
    have hc' : ∑ o : Option ι, c' o = 0 := by
      rw [Fintype.sum_option]; simp only [c', Option.elim_none, Option.elim_some, S, neg_add_cancel]
    have hle := (TauCeti.isConditionallyNegDef_iff.mpr hcnd).sum_nonpos v' hc'
    have hexp₁ : (∑ o₁ : Option ι, ∑ o₂ : Option ι, c' o₁ * c' o₂ * ρ (v' o₁) (v' o₂)) =
        (∑ i : ι, ∑ j : ι, c i * c j * ρ (v i) (v j)) - 2 * S * (∑ i : ι, c i * ρ (v i) x₀) := by
      simp only [Fintype.sum_option, v', c', Option.elim_none, Option.elim_some, hdiag x₀,
        mul_zero, zero_add, Finset.sum_add_distrib]
      have h1 : (∑ i : ι, c i * -S * ρ (v i) x₀) = -S * ∑ i : ι, c i * ρ (v i) x₀ := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have h2 : (∑ j : ι, -S * c j * ρ x₀ (v j)) = -S * ∑ j : ι, c j * ρ (v j) x₀ := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hsymm x₀ (v j)]; ring
      rw [h1, h2]; ring
    linarith [hexp₂ v c]
/-- Operator-valued lift of a scalar real kernel `K : V → V → ℝ` when positive semidefinite (and `0`
otherwise), supplying the operator kernel input for `RKHS.OfKernel`. -/
noncomputable def aronszajnKernelOp {V : Type*} (K : V → V → ℝ) : Matrix V V (ℝ →L[ℝ] ℝ) := by
  classical exact if Matrix.PosSemidef K then TauCeti.positiveDefiniteKernelOperator K else 0
private lemma posSemidef_aronszajnKernelOp {V : Type*} (K : V → V → ℝ) : (aronszajnKernelOp
    K).PosSemidef := by
  classical dsimp only [aronszajnKernelOp]; split_ifs with hK
  · exact TauCeti.posSemidef_positiveDefiniteKernelOperator hK
  · exact RKHS.posSemidef_iff_re_sum_kernel'.mpr ⟨by ext; simp, fun _ ↦ by simp⟩
/-- Positive-semidefiniteness `Fact` witness for `aronszajnKernelOp K`. -/
instance instFactPosSemidefAronszajnKernelOp {V : Type*} (K : V → V → ℝ) :
    Fact (aronszajnKernelOp K).PosSemidef := ⟨posSemidef_aronszajnKernelOp K⟩
/-- Canonical Moore--Aronszajn reproducing kernel Hilbert space $H_K$ of `K : V → V → ℝ`. -/
noncomputable abbrev AronszajnRKHS {V : Type*} (K : V → V → ℝ) :=
  RKHS.OfKernel (aronszajnKernelOp K)
/-- Reproducing kernel identity for `AronszajnRKHS K` when `K` is positive semidefinite. -/
theorem kernel_aronszajnRKHS {V : Type*} {K : V → V → ℝ} (hK : Matrix.PosSemidef K) (x y : V) :
    RKHS.kernel (AronszajnRKHS K) x y 1 = K x y := by
  classical rw [RKHS.OfKernel.kernel_ofKernel]; dsimp only [aronszajnKernelOp]; split_ifs
  rw [TauCeti.positiveDefiniteKernelOperator_apply, mul_one]
/-- Inner product of canonical feature vectors in `AronszajnRKHS K` recovers `K x y`. -/
theorem inner_kerFun_aronszajnRKHS {V : Type*} {K : V → V → ℝ}
    (hK : Matrix.PosSemidef K) (x y : V) :
    ⟪RKHS.kerFun (AronszajnRKHS K) x 1, RKHS.kerFun (AronszajnRKHS K) y 1⟫ = K x y :=
  (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq (kernel_aronszajnRKHS hK)).2 x y
/-- **Moore--Aronszajn canonical feature isometric recovery** ($\|h_x - h_y\|_{H_K}^2 = \rho(x, y)$)
in `AronszajnRKHS (distKernel ρ x₀)`. -/
theorem dist_kerFun_aronszajnRKHS_distKernel_sq {V : Type*} {ρ : V → V → ℝ} (hρ :
    IsNegTypeSemimetric ρ) (x₀ x y : V) : ‖RKHS.kerFun (AronszajnRKHS (distKernel ρ x₀)) x 1 -
    RKHS.kerFun (AronszajnRKHS (distKernel ρ x₀)) y 1‖ ^ 2 = ρ x y := by
  have hpsd := (posSemidef_distKernel_iff hρ.1 hρ.2.2.symm x₀).mpr hρ.2.2
  rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    inner_kerFun_aronszajnRKHS hpsd x x, inner_kerFun_aronszajnRKHS hpsd x y,
    inner_kerFun_aronszajnRKHS hpsd y y]
  linarith [distKernel_diag_sub_eq hρ.1 x₀ x y]
/-- **Hilbert-space feature realization of negative-type semimetrics**: `ρ x y = ‖φ x - φ y‖ ^ 2`.
-/
theorem exists_hilbert_feature_of_isNegTypeSemimetric.{u} {V : Type u} {ρ : V → V → ℝ} (hρ :
    IsNegTypeSemimetric ρ) : ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
    (_ : CompleteSpace H) (φ : V → H), ∀ x y : V, ρ x y = ‖φ x - φ y‖ ^ 2 := by
  by_cases hV : Nonempty V
  · obtain ⟨x₀⟩ := hV
    exact ⟨AronszajnRKHS (distKernel ρ x₀), inferInstance, inferInstance, inferInstance,
      fun x ↦ RKHS.kerFun (AronszajnRKHS (distKernel ρ x₀)) x 1,
      fun x y ↦ (dist_kerFun_aronszajnRKHS_distKernel_sq hρ x₀ x y).symm⟩
  · have : IsEmpty V := not_nonempty_iff.mp hV
    exact ⟨AronszajnRKHS (fun _ _ : V ↦ 0), inferInstance, inferInstance, inferInstance,
      fun x ↦ isEmptyElim x, fun x ↦ isEmptyElim x⟩
/-- Symmetry of $\sqrt{\rho}$ for a negative-type semimetric. -/
theorem sqrt_symm_of_isNegTypeSemimetric {V : Type*} {ρ : V → V → ℝ}
    (hρ : IsNegTypeSemimetric ρ) (x y : V) :
    Real.sqrt (ρ x y) = Real.sqrt (ρ y x) := by rw [hρ.2.2.symm x y]
/-- Diagonal vanishing of $\sqrt{\rho}$ for a negative-type semimetric. -/
theorem sqrt_self_of_isNegTypeSemimetric {V : Type*} {ρ : V → V → ℝ}
    (hρ : IsNegTypeSemimetric ρ) (x : V) :
    Real.sqrt (ρ x x) = 0 := by rw [hρ.1 x, Real.sqrt_zero]
/-- **Schoenberg--Sejdinovic square-root metric inequality** for a negative-type semimetric. -/
theorem sqrt_triangle_of_isNegTypeSemimetric {V : Type*} {ρ : V → V → ℝ} (hρ : IsNegTypeSemimetric
    ρ) (x y z : V) : Real.sqrt (ρ x z) ≤ Real.sqrt (ρ x y) + Real.sqrt (ρ y z) := by
  obtain ⟨H, _, _, _, φ, hφ⟩ := exists_hilbert_feature_of_isNegTypeSemimetric hρ
  have hsq : ∀ a b : V, Real.sqrt (ρ a b) = ‖φ a - φ b‖ := fun a b ↦ by
    rw [hφ a b, Real.sqrt_sq (norm_nonneg _)]
  rw [hsq x z, hsq x y, hsq y z, ← sub_add_sub_cancel (φ x) (φ y) (φ z)]; exact norm_add_le _ _
/-- Norm of the canonical scalar feature vector: `‖RKHS.kerFun H x 1‖ = Real.sqrt (K x x)`. -/
theorem norm_kerFun_one_eq_sqrt {V H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H V ℝ] {K : V → V → ℝ} (hK : ∀ x y, RKHS.kernel H x y 1 = K x y) (x :
    V) : ‖RKHS.kerFun H x 1‖ = Real.sqrt (K x x) := by
  have hin : ⟪RKHS.kerFun H x 1, RKHS.kerFun H x 1⟫ = K x x :=
    (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq hK).2 x x
  rw [real_inner_self_eq_norm_sq] at hin; rw [← hin, Real.sqrt_sq (norm_nonneg _)]
/-- Bochner integrability of `x ↦ RKHS.kerFun H x 1` from joint continuity of `K` and integrability
of `x ↦ Real.sqrt (K x x)` on a second-countable Borel space. -/
theorem integrable_kerFun_of_integrable_sqrt {V H : Type*} [TopologicalSpace V] [MeasurableSpace V]
    [BorelSpace V] [SecondCountableTopology V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H V ℝ] {K : V → V → ℝ} (hK : ∀ x y, RKHS.kernel H x y 1 = K x y) (hKc
    : Continuous (Function.uncurry K)) {P : Measure V} (hsqrt : Integrable (fun x ↦ Real.sqrt (K x
    x)) P) : Integrable (fun x ↦ RKHS.kerFun H x 1) P := by
  have hin := (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq hK).2
  have hcont : Continuous (fun x : V ↦ RKHS.kerFun H x 1) := by
    refine continuous_iff_continuousAt.mpr fun x₀ ↦ tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    have hsq : Tendsto (fun x : V ↦ ‖RKHS.kerFun H x 1 - RKHS.kerFun H x₀ 1‖ ^ 2)
        (𝓝 x₀) (𝓝 0) := by
      have hexp : (fun x : V ↦ ‖RKHS.kerFun H x 1 - RKHS.kerFun H x₀ 1‖ ^ 2) =
          fun x ↦ K x x - 2 * K x x₀ + K x₀ x₀ := funext fun x ↦ by
        rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          hin x x, hin x x₀, hin x₀ x₀]
      have hc : Continuous (fun x : V ↦ K x x - 2 * K x x₀ + K x₀ x₀) :=
        ((hKc.comp (continuous_id.prodMk continuous_id)).sub
          ((continuous_const.mul (hKc.comp (continuous_id.prodMk continuous_const))))).add
          continuous_const
      rw [hexp, show (0 : ℝ) = K x₀ x₀ - 2 * K x₀ x₀ + K x₀ x₀ by ring]; exact hc.tendsto x₀
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt
  exact hsqrt.mono' hcont.stronglyMeasurable.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [norm_kerFun_one_eq_sqrt hK x])
/-- Bochner integrability of `x ↦ RKHS.kerFun H x 1` for a bounded jointly continuous kernel on a
second-countable Borel probability space. -/
theorem integrable_kerFun_of_bounded {V H : Type*} [TopologicalSpace V] [MeasurableSpace V]
    [BorelSpace V] [SecondCountableTopology V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H V ℝ] {K : V → V → ℝ} (hK : ∀ x y, RKHS.kernel H x y 1 = K x y) (hKc
    : Continuous (Function.uncurry K)) {C : ℝ} (hbound : ∀ x, K x x ≤ C) (P : Measure V)
    [IsProbabilityMeasure P] : Integrable (fun x ↦ RKHS.kerFun H x 1) P := by
  have hsc : Continuous (fun x : V ↦ Real.sqrt (K x x)) :=
    Real.continuous_sqrt.comp (hKc.comp (continuous_id.prodMk continuous_id))
  exact integrable_kerFun_of_integrable_sqrt hK hKc
    (Integrable.of_bound hsc.stronglyMeasurable.aestronglyMeasurable (Real.sqrt C)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_sqrt (hbound x)))
/-- Bochner integrability of `x ↦ RKHS.kerFun (AronszajnRKHS K) x 1` for any bounded continuous
positive-semidefinite kernel on a second-countable Borel probability space. -/
theorem integrable_kerFun_aronszajnRKHS_of_bounded {V : Type*} [TopologicalSpace V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] {K : V → V → ℝ}
    (hK : Matrix.PosSemidef K) (hKc : Continuous (Function.uncurry K)) {C : ℝ}
    (hbound : ∀ x, K x x ≤ C) (P : Measure V) [IsProbabilityMeasure P] :
    Integrable (fun x ↦ RKHS.kerFun (AronszajnRKHS K) x 1) P :=
  integrable_kerFun_of_bounded (kernel_aronszajnRKHS hK) hKc hbound P
/-- Quadratic kernel maximum mean discrepancy on a measurable space `V`. -/
noncomputable def mmdSq {V : Type*} [MeasurableSpace V] (K : V → V → ℝ) (P Q : Measure V) : ℝ :=
  (∫ x, ∫ x', K x x' ∂P ∂P) + (∫ y, ∫ y', K y y' ∂Q ∂Q) - 2 * ∫ x, ∫ y, K x y ∂Q ∂P
lemma mmdSq_def {V : Type*} [MeasurableSpace V] (K : V → V → ℝ) (P Q : Measure V) : mmdSq K P Q =
      (∫ x, ∫ x', K x x' ∂P ∂P) + (∫ y, ∫ y', K y y' ∂Q ∂Q) - 2 * ∫ x, ∫ y, K x y ∂Q ∂P := by rfl
@[simp, grind =] theorem mmdSq_self {V : Type*} [MeasurableSpace V] (K : V → V → ℝ)
    (P : Measure V) : mmdSq K P P = 0 := by rw [mmdSq_def]; ring
/-- Squared MMD in `AronszajnRKHS K` equals `mmdSq K P Q`. -/
theorem mmd_aronszajnRKHS_sq_eq_mmdSq {V : Type*} [MeasurableSpace V] {K : V → V → ℝ}
    (hK : Matrix.PosSemidef K) {P Q : Measure V}
    (hP : Integrable (fun x ↦ RKHS.kerFun (AronszajnRKHS K) x 1) P)
    (hQ : Integrable (fun y ↦ RKHS.kerFun (AronszajnRKHS K) y 1) Q) :
    RKHS.mmd (AronszajnRKHS K) P Q ^ 2 = mmdSq K P Q := by
  have hsymm : ∀ x y, K x y = K y x := fun x y ↦ by simpa using hK.isHermitian.apply y x
  have hP' : Integrable (RKHS.featureMap (AronszajnRKHS K)) P := hP
  have hQ' : Integrable (RKHS.featureMap (AronszajnRKHS K)) Q := hQ
  have hint : ∀ {μ ν : Measure V}, Integrable (RKHS.featureMap (AronszajnRKHS K)) μ →
      Integrable (RKHS.featureMap (AronszajnRKHS K)) ν →
      ⟪RKHS.meanEmbedding (AronszajnRKHS K) μ, RKHS.meanEmbedding (AronszajnRKHS K) ν⟫ =
        ∫ x, ∫ y, K x y ∂ν ∂μ := fun {μ ν} hμ hν ↦ by
    rw [real_inner_comm, RKHS.inner_meanEmbedding_eq_double_integral hν hμ]
    exact integral_congr_ae (ae_of_all _ fun x ↦ integral_congr_ae (ae_of_all _ fun y ↦ by
      dsimp only; rw [kernel_aronszajnRKHS hK, hsymm y x]))
  rw [RKHS.mmd_def, norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    hint hP' hP', hint hQ' hQ', hint hP' hQ', mmdSq_def]; ring
/-- Nonnegativity of `mmdSq K P Q` for any bounded continuous positive-semidefinite kernel. -/
theorem mmdSq_nonneg_of_posSemidef_of_bounded {V : Type*} [TopologicalSpace V] [MeasurableSpace V]
    [BorelSpace V] [SecondCountableTopology V] {K : V → V → ℝ} (hK : Matrix.PosSemidef K) (hKc :
    Continuous (Function.uncurry K)) {C : ℝ} (hbound : ∀ x, K x x ≤ C) (P Q : Measure V)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] : 0 ≤ mmdSq K P Q := by
  rw [← mmd_aronszajnRKHS_sq_eq_mmdSq hK
    (integrable_kerFun_aronszajnRKHS_of_bounded hK hKc hbound P)
    (integrable_kerFun_aronszajnRKHS_of_bounded hK hKc hbound Q)]; exact sq_nonneg _
private lemma integral_distKernel_prob {V : Type*} [MeasurableSpace V] {ρ : V → V → ℝ} (x₀ : V) {μ ν
    : Measure V} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ₀ : Integrable (fun x ↦ ρ x
    x₀) μ) (hν₀ : Integrable (fun y ↦ ρ y x₀) ν) (hμν : Integrable (Function.uncurry ρ) (μ.prod ν))
    : 2 * (∫ x, ∫ y, distKernel ρ x₀ x y ∂ν ∂μ) = (∫ x, ρ x x₀ ∂μ) + (∫ y, ρ y x₀ ∂ν) - ∫ x, ∫ y, ρ
    x y ∂ν ∂μ := by
  have hρ_int : Integrable (fun p : V × V ↦ ρ p.1 p.2) (μ.prod ν) := hμν
  have hsum_int : Integrable (fun p : V × V ↦ ρ p.1 x₀ + ρ p.2 x₀) (μ.prod ν) :=
    (hμ₀.comp_fst ν).add (hν₀.comp_snd μ)
  have hk_prod : Integrable (fun p : V × V ↦ 2 * distKernel ρ x₀ p.1 p.2) (μ.prod ν) :=
    (hsum_int.sub hρ_int).congr
      (ae_of_all _ fun _ ↦ by simp only [Pi.sub_apply, distKernel_def]; ring)
  have h2 : 2 * (∫ x, ∫ y, distKernel ρ x₀ x y ∂ν ∂μ) =
      ∫ x, ∫ y, 2 * distKernel ρ x₀ x y ∂ν ∂μ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ (integral_const_mul 2 _).symm)
  have hcongr : (fun z : V × V ↦ 2 * distKernel ρ x₀ z.1 z.2) =
      fun z ↦ (ρ z.1 x₀ + ρ z.2 x₀) - ρ z.1 z.2 := funext fun _ ↦ by rw [distKernel_def]; ring
  rw [h2, ← integral_prod (fun p : V × V ↦ 2 * distKernel ρ x₀ p.1 p.2) hk_prod, hcongr,
    integral_sub hsum_int hρ_int, integral_add (hμ₀.comp_fst ν) (hν₀.comp_snd μ),
    integral_prod (fun p : V × V ↦ ρ p.1 p.2) hρ_int,
    integral_prod (fun p : V × V ↦ ρ p.1 x₀) (hμ₀.comp_fst ν),
    integral_prod (fun p : V × V ↦ ρ p.2 x₀) (hν₀.comp_snd μ)]; simp
/-- **Sejdinovic et al. equivalence**: `genEnergyDist ρ P Q = 2 * mmdSq (distKernel ρ x₀) P Q`. -/
theorem genEnergyDist_eq_two_mul_mmdSq_distKernel {V : Type*} [MeasurableSpace V] {ρ : V → V → ℝ}
    (x₀ : V) {P Q : Measure V} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hP₀ : Integrable
    (fun x ↦ ρ x x₀) P) (hQ₀ : Integrable (fun y ↦ ρ y x₀) Q) (hPP : Integrable (Function.uncurry ρ)
    (P.prod P)) (hQQ : Integrable (Function.uncurry ρ) (Q.prod Q)) (hPQ : Integrable
    (Function.uncurry ρ) (P.prod Q)) : genEnergyDist ρ P Q = 2 * mmdSq (distKernel ρ x₀) P Q := by
  rw [genEnergyDist_def, mmdSq_def]
  linarith [integral_distKernel_prob x₀ hP₀ hP₀ hPP, integral_distKernel_prob x₀ hQ₀ hQ₀ hQQ,
    integral_distKernel_prob x₀ hP₀ hQ₀ hPQ]
/-- **Sejdinovic et al. equivalence in `AronszajnRKHS`**: `genEnergyDist ρ P Q = 2 * RKHS.mmd
(AronszajnRKHS (distKernel ρ x₀)) P Q ^ 2`. -/
theorem genEnergyDist_eq_two_mul_mmd_aronszajnRKHS_sq {V : Type*} [MeasurableSpace V] {ρ : V → V →
    ℝ} (hρ : IsNegTypeSemimetric ρ) (x₀ : V) {P Q : Measure V} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hP₀ : Integrable (fun x ↦ ρ x x₀) P) (hQ₀ : Integrable (fun y ↦ ρ y
    x₀) Q) (hPP : Integrable (Function.uncurry ρ) (P.prod P)) (hQQ : Integrable (Function.uncurry ρ)
    (Q.prod Q)) (hPQ : Integrable (Function.uncurry ρ) (P.prod Q)) (hPK : Integrable (fun x ↦
    RKHS.kerFun (AronszajnRKHS (distKernel ρ x₀)) x 1) P) (hQK : Integrable (fun y ↦ RKHS.kerFun
    (AronszajnRKHS (distKernel ρ x₀)) y 1) Q) : genEnergyDist ρ P Q = 2 * RKHS.mmd (AronszajnRKHS
    (distKernel ρ x₀)) P Q ^ 2 := by
  rw [mmd_aronszajnRKHS_sq_eq_mmdSq ((posSemidef_distKernel_iff hρ.1 hρ.2.2.symm x₀).mpr hρ.2.2)
    hPK hQK]
  exact genEnergyDist_eq_two_mul_mmdSq_distKernel x₀ hP₀ hQ₀ hPP hQQ hPQ

/-! ### 3. Characteristic Kernels (Gaussian, Laplacian, and Rational Quadratic) -/
/-- A positive-semidefinite kernel `K` is **characteristic** if `mmdSq K P Q = 0 ↔ P = Q` on
probability measures. -/
def IsCharacteristicKernel {V : Type*} [MeasurableSpace V] (K : V → V → ℝ) : Prop :=
  Matrix.PosSemidef K ∧
    ∀ P Q : Measure V, IsProbabilityMeasure P → IsProbabilityMeasure Q → (mmdSq K P Q = 0 ↔ P = Q)
@[simp, grind =] theorem isCharacteristicKernel_iff {V : Type*} [MeasurableSpace V]
    {K : V → V → ℝ} : IsCharacteristicKernel K ↔ Matrix.PosSemidef K ∧
      ∀ P Q : Measure V, IsProbabilityMeasure P → IsProbabilityMeasure Q →
        (mmdSq K P Q = 0 ↔ P = Q) := by rfl
/-- Gaussian RBF kernel $K_\sigma(x, y) = \exp(-\sigma \|x - y\|^2)$ on `EuclideanSpace ℝ (Fin d)`.
-/
noncomputable def gaussianKernel {d : ℕ} (σ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-σ * ‖x - y‖ ^ 2)
lemma gaussianKernel_def {d : ℕ} (σ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    gaussianKernel σ x y = Real.exp (-σ * ‖x - y‖ ^ 2) := by rfl
@[simp, grind =] theorem gaussianKernel_self {d : ℕ} (σ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianKernel σ x x = 1 := by simp [gaussianKernel_def]
theorem gaussianKernel_symm {d : ℕ} (σ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : gaussianKernel σ x y
    = gaussianKernel σ y x := by
  rw [gaussianKernel_def, gaussianKernel_def, norm_sub_rev]
theorem gaussianKernel_nonneg {d : ℕ} (σ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ gaussianKernel σ x y := (Real.exp_pos _).le
theorem gaussianKernel_le_one {d : ℕ} {σ : ℝ} (hσ : 0 ≤ σ)
    (x y : EuclideanSpace ℝ (Fin d)) : gaussianKernel σ x y ≤ 1 :=
  Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖x - y‖])
theorem continuous_gaussianKernel {d : ℕ} (σ : ℝ) : Continuous (Function.uncurry (gaussianKernel σ
    (d := d))) := by
  change Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
    Real.exp (-σ * ‖p.1 - p.2‖ ^ 2)); fun_prop
/-- One-dimensional Laplacian kernel $K_\sigma(x, y) = \exp(-\sigma |x - y|)$ on `ℝ`. -/
noncomputable def laplacianKernel (σ : ℝ) (x y : ℝ) : ℝ := Real.exp (-σ * |x - y|)
lemma laplacianKernel_def (σ : ℝ) (x y : ℝ) :
    laplacianKernel σ x y = Real.exp (-σ * |x - y|) := by rfl
@[simp, grind =] theorem laplacianKernel_self (σ : ℝ) (x : ℝ) : laplacianKernel σ x x = 1 := by
  simp [laplacianKernel_def]
theorem laplacianKernel_symm (σ : ℝ) (x y : ℝ) : laplacianKernel σ x y = laplacianKernel σ y x := by
  rw [laplacianKernel_def, laplacianKernel_def, abs_sub_comm]
theorem laplacianKernel_nonneg (σ : ℝ) (x y : ℝ) : 0 ≤ laplacianKernel σ x y := (Real.exp_pos _).le
theorem laplacianKernel_le_one {σ : ℝ} (hσ : 0 ≤ σ) (x y : ℝ) : laplacianKernel σ x y ≤ 1 :=
  Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg (x - y)])
theorem continuous_laplacianKernel (σ : ℝ) : Continuous (Function.uncurry (laplacianKernel σ)) := by
  change Continuous (fun p : ℝ × ℝ ↦ Real.exp (-σ * |p.1 - p.2|)); fun_prop
private lemma isOpenPosMeasure_stdGaussian (d : ℕ) : (ProbabilityTheory.stdGaussian (EuclideanSpace
    ℝ (Fin d))).IsOpenPosMeasure := by
  have h1 : (ProbabilityTheory.gaussianReal 0 1).IsOpenPosMeasure :=
    (ProbabilityTheory.gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  have hpi :
      (Measure.pi (fun _ : Fin d ↦ ProbabilityTheory.gaussianReal 0 1)).IsOpenPosMeasure := by
    refine ⟨fun U hU ⟨x, hx⟩ hzero ↦ ?_⟩; obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx
    have hb0 : Measure.pi (fun _ : Fin d ↦ ProbabilityTheory.gaussianReal 0 1)
        (Metric.ball x r) = 0 := nonpos_iff_eq_zero.mp ((measure_mono hball).trans_eq hzero)
    rw [Measure.pi_ball _ x hr, Finset.prod_eq_zero_iff] at hb0; obtain ⟨i, _, hi⟩ := hb0
    exact Metric.isOpen_ball.measure_ne_zero _ ⟨x i, Metric.mem_ball_self hr⟩ hi
  rw [← ProbabilityTheory.map_pi_eq_stdGaussian]
  exact Continuous.isOpenPosMeasure_map (by fun_prop) (WithLp.equiv 2 (Fin d → ℝ)).symm.surjective
private lemma isOpenPosMeasure_cauchyMeasure_pos {γ : ℝ≥0} (hγ : γ ≠ 0) :
    (ProbabilityTheory.cauchyMeasure 0 γ).IsOpenPosMeasure := by
  have hac : volume ≪ ProbabilityTheory.cauchyMeasure 0 γ := by
    rw [ProbabilityTheory.cauchyMeasure_of_scale_ne_zero 0 hγ]
    exact withDensity_absolutelyContinuous'
      (ProbabilityTheory.measurable_cauchyPDF 0 γ).aemeasurable
      (ae_of_all _ fun x ↦ (ENNReal.ofReal_pos.mpr (ProbabilityTheory.cauchyPDF_pos 0 hγ x)).ne')
  exact hac.isOpenPosMeasure
/-- For `0 < σ`, `gaussianKernel σ` is strictly positive definite on `EuclideanSpace ℝ (Fin d)`. -/
theorem isStrictlyPosDef_gaussianKernel {d : ℕ} {σ : ℝ} (hσ : 0 < σ) : Matrix.IsStrictlyPosDef
    (gaussianKernel σ (d := d)) := by
  let μ := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))
  have : μ.IsOpenPosMeasure := isOpenPosMeasure_stdGaussian d
  have hre := Matrix.IsStrictlyPosDef.re (TauCeti.isStrictlyPositiveDefiniteSub_iff.mp
    ((TauCeti.isStrictlyPositiveDefiniteSub_charFun μ).comp_smul_of_ne_zero
      (c := Real.sqrt (2 * σ)) (Real.sqrt_ne_zero'.mpr (by positivity))))
  have heq : (fun x y : EuclideanSpace ℝ (Fin d) ↦
      RCLike.re (MeasureTheory.charFun μ (Real.sqrt (2 * σ) • (x - y)))) = gaussianKernel σ := by
    ext x y; rw [ProbabilityTheory.charFun_stdGaussian]
    have hn : -‖Real.sqrt (2 * σ) • (x - y)‖ ^ 2 / 2 = -σ * ‖x - y‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt (by positivity)]; ring
    rw [show -(‖Real.sqrt (2 * σ) • (x - y)‖ : ℂ) ^ 2 / 2 = ((-σ * ‖x - y‖ ^ 2 : ℝ) : ℂ) by
      exact_mod_cast hn, RCLike.re_eq_complex_re, Complex.exp_ofReal_re, gaussianKernel_def]
  exact heq ▸ hre
/-- For `0 ≤ σ`, `gaussianKernel σ` is positive semidefinite on `EuclideanSpace ℝ (Fin d)`. -/
theorem posSemidef_gaussianKernel {d : ℕ} {σ : ℝ} (hσ : 0 ≤ σ) : Matrix.PosSemidef (gaussianKernel σ
    (d := d)) := by
  rcases hσ.eq_or_lt with rfl | hpos
  · exact (show gaussianKernel (0 : ℝ) (d := d) = fun _ _ ↦ (1 : ℝ) by
      ext; simp [gaussianKernel_def]) ▸ TauCeti.posSemidef_const_one
  · exact (isStrictlyPosDef_gaussianKernel hpos).posSemidef
/-- For `0 < σ`, `laplacianKernel σ` is strictly positive definite on `ℝ`. -/
theorem isStrictlyPosDef_laplacianKernel {σ : ℝ} (hσ : 0 < σ) : Matrix.IsStrictlyPosDef
    (laplacianKernel σ) := by
  let γ : ℝ≥0 := ⟨σ, hσ.le⟩; let μ := ProbabilityTheory.cauchyMeasure 0 γ
  have : μ.IsOpenPosMeasure :=
    isOpenPosMeasure_cauchyMeasure_pos (fun h ↦ hσ.ne' (congrArg NNReal.toReal h))
  have hre := Matrix.IsStrictlyPosDef.re
    (TauCeti.isStrictlyPositiveDefiniteSub_iff.mp (TauCeti.isStrictlyPositiveDefiniteSub_charFun μ))
  have heq : (fun x y : ℝ ↦ RCLike.re (MeasureTheory.charFun μ (x - y))) = laplacianKernel σ := by
    ext x y; rw [TauCeti.Probability.charFun_cauchyMeasure]
    have hc : ((x - y : ℝ) : ℂ) * (0 : ℝ) * Complex.I - ((γ : ℝ) : ℂ) * (|x - y| : ℝ) =
        ((-σ * |x - y| : ℝ) : ℂ) := by
      change ((x - y : ℝ) : ℂ) * 0 * Complex.I - (σ : ℂ) * (|x - y| : ℝ) = _; push_cast; ring
    rw [hc, RCLike.re_eq_complex_re, Complex.exp_ofReal_re, laplacianKernel_def]
  exact heq ▸ hre
/-- For `0 ≤ σ`, `laplacianKernel σ` is positive semidefinite on `ℝ`. -/
theorem posSemidef_laplacianKernel {σ : ℝ} (hσ : 0 ≤ σ) : Matrix.PosSemidef (laplacianKernel σ) :=
    by
  rcases hσ.eq_or_lt with rfl | hpos
  · exact (show laplacianKernel 0 = fun _ _ ↦ (1 : ℝ) by ext; simp [laplacianKernel_def]) ▸
      TauCeti.posSemidef_const_one
  · exact (isStrictlyPosDef_laplacianKernel hpos).posSemidef
private lemma mmdSq_charFun_measure {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] (ν : Measure V)
    [IsProbabilityMeasure ν] {K : V → V → ℝ} (hchar : ∀ z : V, MeasureTheory.charFun ν z = (K z 0 :
    ℂ)) (hdiff : ∀ x y : V, K x y = K (x - y) 0) (P Q : Measure V) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] : mmdSq K P Q = ∫ ω, ‖MeasureTheory.charFun P ω - MeasureTheory.charFun
    Q ω‖ ^ 2 ∂ν := by
  let Ψ : V × (V × V) → ℂ := fun q ↦
    Complex.exp ((⟪q.2.1, q.1⟫ : ℂ) * Complex.I) *
      conj (Complex.exp ((⟪q.2.2, q.1⟫ : ℂ) * Complex.I))
  have hpair : ∀ (μ₁ μ₂ : Measure V) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂],
      Integrable (fun ω ↦ (MeasureTheory.charFun μ₁ ω * conj (MeasureTheory.charFun μ₂ ω)).re) ν ∧
      (∫ x, ∫ y, K x y ∂μ₂ ∂μ₁) =
        ∫ ω, (MeasureTheory.charFun μ₁ ω * conj (MeasureTheory.charFun μ₂ ω)).re ∂ν := by
    intro μ₁ μ₂ _ _
    have hΨ_int : Integrable Ψ (ν.prod (μ₁.prod μ₂)) :=
      Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
        (ae_of_all _ fun _ ↦ by simp [Ψ, Complex.norm_exp_ofReal_mul_I])
    have hs_xy : ∀ p : V × V, (∫ ω, Ψ (ω, p) ∂ν) = (K p.1 p.2 : ℂ) := fun p ↦ by
      have heq : (fun ω : V ↦ Ψ (ω, p)) = fun ω ↦ Complex.exp ((⟪ω, p.1 - p.2⟫ : ℂ) * Complex.I) :=
        funext fun ω ↦ by
          simp only [Ψ, ← Complex.exp_conj, ← Complex.exp_add]; congr 1
          rw [map_mul, Complex.conj_ofReal, Complex.conj_I, real_inner_comm (p.1 - p.2) ω,
            inner_sub_left p.1 p.2 ω, Complex.ofReal_sub]; ring
      rw [heq, ← MeasureTheory.charFun_apply, hchar (p.1 - p.2), ← hdiff p.1 p.2]
    have hs_ω : ∀ ω : V, (∫ p, Ψ (ω, p) ∂(μ₁.prod μ₂)) =
        MeasureTheory.charFun μ₁ ω * conj (MeasureTheory.charFun μ₂ ω) := fun ω ↦ by
      simp only [Ψ]; rw [integral_prod_mul (f := fun x : V ↦ Complex.exp ((⟪x, ω⟫ : ℂ) * Complex.I))
          (g := fun y : V ↦ conj (Complex.exp ((⟪y, ω⟫ : ℂ) * Complex.I))),
        ← MeasureTheory.charFun_apply, integral_conj, ← MeasureTheory.charFun_apply]
    have hC_int : Integrable (fun p : V × V ↦ (K p.1 p.2 : ℂ)) (μ₁.prod μ₂) :=
      hΨ_int.integral_prod_right.congr (ae_of_all _ hs_xy)
    have hω_int : Integrable (fun ω : V ↦
        MeasureTheory.charFun μ₁ ω * conj (MeasureTheory.charFun μ₂ ω)) ν :=
      hΨ_int.integral_prod_left.congr (ae_of_all _ hs_ω)
    have hre := congrArg Complex.reCLM
      ((integral_congr_ae (ae_of_all _ fun p ↦ (hs_xy p).symm)).trans
        (((integral_prod_symm Ψ hΨ_int).symm.trans (integral_prod Ψ hΨ_int)).trans
          (integral_congr_ae (ae_of_all _ hs_ω))))
    rw [← Complex.reCLM.integral_comp_comm hC_int, ← Complex.reCLM.integral_comp_comm hω_int] at hre
    exact ⟨Complex.reCLM.integrable_comp hω_int, (integral_prod (fun p : V × V ↦ K p.1 p.2)
      (Complex.reCLM.integrable_comp hC_int)).symm.trans hre⟩
  obtain ⟨hPP_int, hPP⟩ := hpair P P; obtain ⟨hQQ_int, hQQ⟩ := hpair Q Q
  obtain ⟨hPQ_int, hPQ⟩ := hpair P Q
  have h12 : Integrable (fun ω ↦
      (MeasureTheory.charFun P ω * conj (MeasureTheory.charFun P ω)).re +
      (MeasureTheory.charFun Q ω * conj (MeasureTheory.charFun Q ω)).re) ν := hPP_int.add hQQ_int
  rw [mmdSq_def, hPP, hQQ, hPQ, ← integral_add hPP_int hQQ_int, ← integral_const_mul,
    ← integral_sub h12 (hPQ_int.const_mul 2)]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_); dsimp only [Complex.reCLM_apply]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub,
    Complex.mul_conj, Complex.mul_conj, Complex.ofReal_re, Complex.ofReal_re]
/-- Spectral representation of `mmdSq (gaussianKernel σ) P Q` (`0 ≤ σ`) against `stdGaussian`. -/
theorem mmdSq_gaussianKernel_eq_integral_charFun {d : ℕ} {σ : ℝ} (hσ : 0 ≤ σ) (P Q : Measure
    (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] : mmdSq
    (gaussianKernel σ) P Q = ∫ ω, ‖MeasureTheory.charFun P (Real.sqrt (2 * σ) • ω) -
    MeasureTheory.charFun Q (Real.sqrt (2 * σ) • ω)‖ ^ 2 ∂(ProbabilityTheory.stdGaussian
    (EuclideanSpace ℝ (Fin d))) := by
  let μ := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))
  let ν := μ.map (fun ω : EuclideanSpace ℝ (Fin d) ↦ Real.sqrt (2 * σ) • ω)
  have hsmul_aem : AEMeasurable (fun ω : EuclideanSpace ℝ (Fin d) ↦ Real.sqrt (2 * σ) • ω) μ :=
    (continuous_const_smul _).measurable.aemeasurable
  have _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hsmul_aem).mpr inferInstance
  have hchar : ∀ z : EuclideanSpace ℝ (Fin d),
      MeasureTheory.charFun ν z = (gaussianKernel σ z 0 : ℂ) := fun z ↦ by
    rw [MeasureTheory.charFun_map_smul, ProbabilityTheory.charFun_stdGaussian]
    have hn : -‖Real.sqrt (2 * σ) • z‖ ^ 2 / 2 = -σ * ‖z - 0‖ ^ 2 := by
      rw [sub_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt (by positivity)]
      ring
    rw [show -(‖Real.sqrt (2 * σ) • z‖ : ℂ) ^ 2 / 2 = ((-σ * ‖z - 0‖ ^ 2 : ℝ) : ℂ) by
      exact_mod_cast hn, ← Complex.ofReal_exp, gaussianKernel_def]
  have hg_cont : Continuous (fun ω : EuclideanSpace ℝ (Fin d) ↦
      ‖MeasureTheory.charFun P ω - MeasureTheory.charFun Q ω‖ ^ 2) :=
    (((MeasureTheory.continuous_charFun (μ := P)).sub
      (MeasureTheory.continuous_charFun (μ := Q))).norm).pow 2
  rw [mmdSq_charFun_measure ν hchar (fun _ _ ↦ by simp [gaussianKernel_def]) P Q,
    integral_map hsmul_aem hg_cont.aestronglyMeasurable]
/-- Spectral representation of `mmdSq (laplacianKernel σ) P Q` (`0 < σ`) against the symmetric
Cauchy law of scale `σ`. -/
theorem mmdSq_laplacianKernel_eq_integral_charFun {σ : ℝ} (hσ : 0 < σ) (P Q : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] : mmdSq (laplacianKernel σ) P Q = ∫ ω,
    ‖MeasureTheory.charFun P ω - MeasureTheory.charFun Q ω‖ ^ 2 ∂(ProbabilityTheory.cauchyMeasure 0
    ⟨σ, hσ.le⟩) := by
  let γ : ℝ≥0 := ⟨σ, hσ.le⟩
  have hchar : ∀ z : ℝ,
      MeasureTheory.charFun (ProbabilityTheory.cauchyMeasure 0 γ) z =
        (laplacianKernel σ z 0 : ℂ) := fun z ↦ by
    rw [TauCeti.Probability.charFun_cauchyMeasure]
    have hc : (z : ℂ) * (0 : ℝ) * Complex.I - ((γ : ℝ) : ℂ) * (|z| : ℝ) =
        ((-σ * |z - 0| : ℝ) : ℂ) := by
      change (z : ℂ) * 0 * Complex.I - (σ : ℂ) * (|z| : ℝ) = _; rw [sub_zero]; push_cast; ring
    rw [hc, ← Complex.ofReal_exp, laplacianKernel_def]
  exact mmdSq_charFun_measure _ hchar (fun _ _ ↦ by simp [laplacianKernel_def]) P Q
private lemma eq_of_integral_charFun_sub_sq_eq_zero {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] [MeasurableSpace V] [BorelSpace V]
    [SecondCountableTopology V] {μ : Measure V} [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] {c :
    ℝ} (hc : c ≠ 0) {P Q : Measure V} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (h0 : ∫ ω,
    ‖MeasureTheory.charFun P (c • ω) - MeasureTheory.charFun Q (c • ω)‖ ^ 2 ∂μ = 0) : P = Q := by
  let g : V → ℝ := fun ω ↦
    ‖MeasureTheory.charFun P (c • ω) - MeasureTheory.charFun Q (c • ω)‖ ^ 2
  have hg_cont : Continuous g :=
    ((((MeasureTheory.continuous_charFun (μ := P)).comp (continuous_const_smul c)).sub
      ((MeasureTheory.continuous_charFun (μ := Q)).comp (continuous_const_smul c))).norm).pow 2
  have hg_int : Integrable g μ := by
    refine Integrable.of_bound hg_cont.aestronglyMeasurable 4 (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hle : ‖MeasureTheory.charFun P (c • ω) - MeasureTheory.charFun Q (c • ω)‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by
        linarith [MeasureTheory.norm_charFun_le_one (μ := P) (c • ω),
          MeasureTheory.norm_charFun_le_one (μ := Q) (c • ω)])
    nlinarith [norm_nonneg (MeasureTheory.charFun P (c • ω) - MeasureTheory.charFun Q (c • ω))]
  have hgez : g = 0 := Measure.eq_of_ae_eq
    ((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hg_int).mp h0) hg_cont continuous_const
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  simpa only [g, Pi.zero_apply, smul_smul, mul_inv_cancel₀ hc, one_smul,
    sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] using congrFun hgez (c⁻¹ • t)
/-- **Gaussian RBF kernel is characteristic**: for every `σ > 0` and dimension `d : ℕ`,
`gaussianKernel σ` is characteristic on `EuclideanSpace ℝ (Fin d)`. -/
theorem isCharacteristicKernel_gaussianKernel {d : ℕ} {σ : ℝ} (hσ : 0 < σ) : IsCharacteristicKernel
    (gaussianKernel σ (d := d)) := by
  refine ⟨posSemidef_gaussianKernel hσ.le, fun P Q hP hQ ↦
    ⟨fun h0 ↦ ?_, fun h ↦ h ▸ mmdSq_self _ P⟩⟩
  have := hP; have := hQ
  have : (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))).IsOpenPosMeasure :=
    isOpenPosMeasure_stdGaussian d
  rw [mmdSq_gaussianKernel_eq_integral_charFun hσ.le P Q] at h0
  exact eq_of_integral_charFun_sub_sq_eq_zero (Real.sqrt_ne_zero'.mpr (by positivity)) h0
/-- **Laplacian kernel is characteristic**: for every `σ > 0`, `laplacianKernel σ` is characteristic
on `ℝ`. -/
theorem isCharacteristicKernel_laplacianKernel {σ : ℝ} (hσ : 0 < σ) : IsCharacteristicKernel
    (laplacianKernel σ) := by
  refine ⟨posSemidef_laplacianKernel hσ.le, fun P Q hP hQ ↦
    ⟨fun h0 ↦ ?_, fun h ↦ h ▸ mmdSq_self _ P⟩⟩
  have := hP; have := hQ; let γ : ℝ≥0 := ⟨σ, hσ.le⟩
  have : (ProbabilityTheory.cauchyMeasure 0 γ).IsOpenPosMeasure :=
    isOpenPosMeasure_cauchyMeasure_pos (fun h ↦ hσ.ne' (congrArg NNReal.toReal h))
  rw [mmdSq_laplacianKernel_eq_integral_charFun hσ P Q] at h0
  exact eq_of_integral_charFun_sub_sq_eq_zero (μ := ProbabilityTheory.cauchyMeasure 0 γ)
    one_ne_zero (by simpa only [one_smul] using h0)
/-- Laplace--Gamma integral identity for negative powers: for `0 < a` and `0 < β`, `a ^ (-β) =
(Real.Gamma β)⁻¹ * ∫ u in Set.Ioi 0, u ^ (β - 1) * Real.exp (-a * u)`. -/
theorem rpow_neg_eq_inv_gamma_mul_integral {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) : a ^ (-β) =
    (Real.Gamma β)⁻¹ * ∫ u in Set.Ioi (0 : ℝ), u ^ (β - 1) * Real.exp (-a * u) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi hβ ha
  have hcongr : (∫ u in Set.Ioi (0 : ℝ), u ^ (β - 1) * Real.exp (-a * u)) =
      ∫ u in Set.Ioi (0 : ℝ), u ^ (β - 1) * Real.exp (-(a * u)) :=
    setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [neg_mul]
  have hG : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  rw [hcongr, h, one_div, Real.inv_rpow ha.le, ← Real.rpow_neg ha.le]; field_simp [hG]
/-- Univariate rational quadratic kernel $K_{c, \beta}(x, y) = (|x - y| + c)^{-\beta}$ on `ℝ`. -/
noncomputable def realRationalQuadraticKernel (c β x y : ℝ) : ℝ := (|x - y| + c) ^ (-β)
lemma realRationalQuadraticKernel_def (c β x y : ℝ) :
    realRationalQuadraticKernel c β x y = (|x - y| + c) ^ (-β) := by rfl
@[simp, grind =] theorem realRationalQuadraticKernel_self (c β x : ℝ) :
    realRationalQuadraticKernel c β x x = c ^ (-β) := by simp [realRationalQuadraticKernel_def]
theorem realRationalQuadraticKernel_symm (c β x y : ℝ) : realRationalQuadraticKernel c β x y =
    realRationalQuadraticKernel c β y x := by
  rw [realRationalQuadraticKernel_def, realRationalQuadraticKernel_def, abs_sub_comm]
theorem realRationalQuadraticKernel_pos {c : ℝ} (hc : 0 < c) (β x y : ℝ) :
    0 < realRationalQuadraticKernel c β x y :=
  Real.rpow_pos_of_pos (by linarith [abs_nonneg (x - y)]) (-β)
theorem realRationalQuadraticKernel_le {c β : ℝ} (hc : 0 < c) (hβ : 0 ≤ β) (x y : ℝ) :
    realRationalQuadraticKernel c β x y ≤ c ^ (-β) := by
  rw [realRationalQuadraticKernel_def, Real.rpow_neg (by linarith [abs_nonneg (x - y)]),
    Real.rpow_neg hc.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hc β)
    (Real.rpow_le_rpow hc.le (by linarith [abs_nonneg (x - y)]) hβ)
theorem continuous_realRationalQuadraticKernel {c : ℝ} (hc : 0 < c) (β : ℝ) : Continuous
    (Function.uncurry (realRationalQuadraticKernel c β)) := by
  change Continuous (fun p : ℝ × ℝ ↦ (|p.1 - p.2| + c) ^ (-β))
  exact Continuous.rpow_const (by fun_prop) fun p ↦ Or.inl (by linarith [abs_nonneg (p.1 - p.2)])
/-- Euclidean rational quadratic kernel $K_{c, \beta}(x, y) = (\|x - y\|^2 + c)^{-\beta}$ on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def rationalQuadraticKernel {d : ℕ} (c β : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ := (‖x - y‖ ^ 2 + c) ^ (-β)
lemma rationalQuadraticKernel_def {d : ℕ} (c β : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    rationalQuadraticKernel c β x y = (‖x - y‖ ^ 2 + c) ^ (-β) := by rfl
@[simp, grind =] theorem rationalQuadraticKernel_self {d : ℕ} (c β : ℝ) (x : EuclideanSpace ℝ (Fin
    d)) : rationalQuadraticKernel c β x x = c ^ (-β) := by
  simp [rationalQuadraticKernel_def]
theorem rationalQuadraticKernel_symm {d : ℕ} (c β : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    rationalQuadraticKernel c β x y = rationalQuadraticKernel c β y x := by
  rw [rationalQuadraticKernel_def, rationalQuadraticKernel_def, norm_sub_rev]
theorem rationalQuadraticKernel_pos {d : ℕ} {c : ℝ} (hc : 0 < c) (β : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : 0 < rationalQuadraticKernel c β x y :=
  Real.rpow_pos_of_pos (by positivity) (-β)
theorem rationalQuadraticKernel_le {d : ℕ} {c β : ℝ} (hc : 0 < c) (hβ : 0 ≤ β) (x y : EuclideanSpace
    ℝ (Fin d)) : rationalQuadraticKernel c β x y ≤ c ^ (-β) := by
  rw [rationalQuadraticKernel_def, Real.rpow_neg (by positivity), Real.rpow_neg hc.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hc β)
    (Real.rpow_le_rpow hc.le (by linarith [sq_nonneg ‖x - y‖]) hβ)
theorem continuous_rationalQuadraticKernel {d : ℕ} {c : ℝ} (hc : 0 < c) (β : ℝ) : Continuous
    (Function.uncurry (rationalQuadraticKernel c β (d := d))) := by
  change Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
    (‖p.1 - p.2‖ ^ 2 + c) ^ (-β))
  exact Continuous.rpow_const (by fun_prop) fun p ↦ Or.inl (by linarith [sq_nonneg ‖p.1 - p.2‖])
/-- Positive Gamma-mixture representation of `realRationalQuadraticKernel c β` over `laplacianKernel
u` (`0 < c`, `0 < β`). -/
theorem realRationalQuadraticKernel_eq_laplacian_mixture {c β : ℝ} (hc : 0 < c) (hβ : 0 < β) (x y :
    ℝ) : realRationalQuadraticKernel c β x y = (Real.Gamma β)⁻¹ * ∫ u in Set.Ioi (0 : ℝ), u ^ (β -
    1) * Real.exp (-c * u) * laplacianKernel u x y := by
  rw [realRationalQuadraticKernel_def,
    rpow_neg_eq_inv_gamma_mul_integral (by linarith [abs_nonneg (x - y)]) hβ]
  congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  rw [laplacianKernel_def, mul_assoc, ← Real.exp_add]; congr 2; ring
/-- Positive Gamma-mixture representation of `rationalQuadraticKernel c β` over `gaussianKernel u`
(`0 < c`, `0 < β`). -/
theorem rationalQuadraticKernel_eq_gaussian_mixture {d : ℕ} {c β : ℝ} (hc : 0 < c) (hβ : 0 < β) (x y
    : EuclideanSpace ℝ (Fin d)) : rationalQuadraticKernel c β x y = (Real.Gamma β)⁻¹ * ∫ u in
    Set.Ioi (0 : ℝ), u ^ (β - 1) * Real.exp (-c * u) * gaussianKernel u x y := by
  rw [rationalQuadraticKernel_def, rpow_neg_eq_inv_gamma_mul_integral (by positivity) hβ]
  congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  rw [gaussianKernel_def, mul_assoc, ← Real.exp_add]; congr 2; ring
private noncomputable def gammaMixWeight (c β u : ℝ) : ℝ := u ^ (β - 1) * Real.exp (-c * u)
private lemma gammaMixWeight_pos {c β u : ℝ} (hu : 0 < u) : 0 < gammaMixWeight c β u :=
  mul_pos (Real.rpow_pos_of_pos hu _) (Real.exp_pos _)
private lemma continuousOn_gammaMixWeight (c β : ℝ) :
    ContinuousOn (gammaMixWeight c β) (Set.Ioi 0) :=
  (ContinuousOn.rpow_const continuousOn_id fun _ hu ↦ Or.inl (ne_of_gt hu)).mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
private lemma integrableOn_gammaMixWeight {c β : ℝ} (hc : 0 < c) (hβ : 0 < β) :
    IntegrableOn (gammaMixWeight c β) (Set.Ioi 0) :=
  (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hβ hc).congr_fun
    (fun _ _ ↦ by simp [gammaMixWeight, neg_mul]) measurableSet_Ioi
private lemma setIntegral_Ioi_pos_of_pos {g : ℝ → ℝ} (hg_int : IntegrableOn g (Set.Ioi 0)) (hg_pos :
    ∀ u ∈ Set.Ioi (0 : ℝ), 0 < g u) : 0 < ∫ u in Set.Ioi (0 : ℝ), g u := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ (hg_pos u hu).le) hg_int]
  exact lt_of_lt_of_le (by simp)
    (measure_mono (show Set.Ioo (0 : ℝ) 1 ⊆ Function.support g ∩ Set.Ioi 0 from
      fun u hu ↦ ⟨(hg_pos u hu.1).ne', hu.1⟩))
private lemma pair_mixture_integral {V : Type*} [TopologicalSpace V] [MeasurableSpace V] [BorelSpace
    V] [SecondCountableTopology V] {ψ : ℝ → V → V → ℝ} {B : ℝ → ℝ} {H : V → V → ℝ} (hψ_cont :
    ContinuousOn (fun q : ℝ × (V × V) ↦ ψ q.1 q.2.1 q.2.2) (Set.Ioi (0 : ℝ) ×ˢ Set.univ))
    (hψ_xy_cont : ∀ u ∈ Set.Ioi (0 : ℝ), Continuous (fun xy : V × V ↦ ψ u xy.1 xy.2)) (hψ_nn : ∀ u ∈
    Set.Ioi (0 : ℝ), ∀ x y : V, 0 ≤ ψ u x y) (hψ_le : ∀ u ∈ Set.Ioi (0 : ℝ), ∀ x y : V, ψ u x y ≤ B
    u) (hψ_int : ∀ x y : V, IntegrableOn (fun u : ℝ ↦ ψ u x y) (Set.Ioi 0)) (hψ_eq : ∀ x y : V, (∫ u
    in Set.Ioi (0 : ℝ), ψ u x y) = H x y) {μ₁ μ₂ : Measure V} [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] (hH_int : Integrable (Function.uncurry H) (μ₁.prod μ₂)) : IntegrableOn
    (fun u : ℝ ↦ ∫ x, ∫ y, ψ u x y ∂μ₂ ∂μ₁) (Set.Ioi 0) ∧ (∫ x, ∫ y, H x y ∂μ₂ ∂μ₁) = ∫ u in Set.Ioi
    (0 : ℝ), ∫ x, ∫ y, ψ u x y ∂μ₂ ∂μ₁ := by
  let ν : Measure ℝ := volume.restrict (Set.Ioi 0)
  let Φ : ℝ × (V × V) → ℝ := fun q ↦ ψ q.1 q.2.1 q.2.2
  have hΦ_meas : AEStronglyMeasurable Φ (ν.prod (μ₁.prod μ₂)) := by
    rw [Measure.restrict_prod_eq_prod_univ (Set.Ioi 0)]
    exact hψ_cont.aestronglyMeasurable (measurableSet_Ioi.prod MeasurableSet.univ)
  have hΦ_int : Integrable Φ (ν.prod (μ₁.prod μ₂)) := by
    rw [integrable_prod_iff' hΦ_meas]
    refine ⟨ae_of_all _ fun xy ↦ hψ_int xy.1 xy.2, hH_int.congr (ae_of_all _ fun xy ↦ ?_)⟩
    have hnn : ∀ᵐ u ∂ν, 0 ≤ Φ (u, xy) :=
      (ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ hψ_nn u hu xy.1 xy.2
    exact (hψ_eq xy.1 xy.2).symm.trans
      (integral_congr_ae (hnn.mono fun _ hu ↦ (Real.norm_of_nonneg hu).symm))
  have hslice : ∀ u ∈ Set.Ioi (0 : ℝ),
      (∫ xy, Φ (u, xy) ∂(μ₁.prod μ₂)) = ∫ x, ∫ y, ψ u x y ∂μ₂ ∂μ₁ := fun u hu ↦
    integral_prod (fun xy : V × V ↦ ψ u xy.1 xy.2)
      (Integrable.of_bound (hψ_xy_cont u hu).stronglyMeasurable.aestronglyMeasurable (B u)
        (ae_of_all _ fun xy ↦ by
          rw [Real.norm_of_nonneg (hψ_nn u hu xy.1 xy.2)]; exact hψ_le u hu xy.1 xy.2))
  refine ⟨IntegrableOn.congr_fun hΦ_int.integral_prod_left hslice measurableSet_Ioi, ?_⟩
  have hlhs : (∫ xy : V × V, ∫ u, Φ (u, xy) ∂ν ∂(μ₁.prod μ₂)) = ∫ x, ∫ y, H x y ∂μ₂ ∂μ₁ :=
    (integral_congr_ae (ae_of_all _ fun (xy : V × V) ↦ hψ_eq xy.1 xy.2)).trans
      (integral_prod (Function.uncurry H) hH_int)
  rw [← hlhs, ← integral_prod_symm Φ hΦ_int, integral_prod Φ hΦ_int]
  exact setIntegral_congr_fun measurableSet_Ioi hslice
private lemma integrableOn_gammaMixWeight_mul {c β : ℝ} (hc : 0 < c) (hβ : 0 < β) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ioi 0)) (hf_nn : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ f u) (hf_le : ∀ u ∈
    Set.Ioi (0 : ℝ), f u ≤ 1) : IntegrableOn (fun u : ℝ ↦ gammaMixWeight c β u * f u) (Set.Ioi 0) :=
    by
  refine (integrableOn_gammaMixWeight hc hβ).mono'
    (((continuousOn_gammaMixWeight c β).mul hf_cont).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [Real.norm_of_nonneg (mul_nonneg (gammaMixWeight_pos hu).le (hf_nn u hu))]
  exact mul_le_of_le_one_right (gammaMixWeight_pos hu).le (hf_le u hu)
private lemma isStrictlyPosDef_of_gamma_mixture {V : Type*} {c β : ℝ} (hc : 0 < c) (hβ : 0 < β) {k :
    ℝ → V → V → ℝ} {K : V → V → ℝ} (hk_cont : ∀ x y : V, ContinuousOn (fun u : ℝ ↦ k u x y) (Set.Ioi
    0)) (hk_nonneg : ∀ u ∈ Set.Ioi (0 : ℝ), ∀ x y : V, 0 ≤ k u x y) (hk_le_one : ∀ u ∈ Set.Ioi (0 :
    ℝ), ∀ x y : V, k u x y ≤ 1) (hk_spd : ∀ u ∈ Set.Ioi (0 : ℝ), Matrix.IsStrictlyPosDef (k u))
    (hK_mix : ∀ x y : V, K x y = (Real.Gamma β)⁻¹ * ∫ u in Set.Ioi (0 : ℝ), gammaMixWeight c β u * k
    u x y) : Matrix.IsStrictlyPosDef K := by
  rw [Matrix.isStrictlyPosDef_iff_sum_pos]
  refine ⟨fun x y ↦ ?_, fun n x hx a ha ↦ ?_⟩
  · simp only [RCLike.conj_to_real, hK_mix]; congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hsym := (Matrix.isStrictlyPosDef_iff_sum_pos.mp (hk_spd u hu)).1 x y
    simp only [RCLike.conj_to_real] at hsym; rw [hsym]
  · have hterm_int : ∀ i j : Fin n, IntegrableOn
        (fun u : ℝ ↦ a i * (gammaMixWeight c β u * k u (x i) (x j)) * a j) (Set.Ioi 0) :=
      fun i j ↦ (integrableOn_gammaMixWeight_mul hc hβ (hk_cont (x i) (x j))
        (fun u hu ↦ hk_nonneg u hu (x i) (x j))
        (fun u hu ↦ hk_le_one u hu (x i) (x j))).const_mul (a i) |>.mul_const (a j)
    let g : ℝ → ℝ := fun u ↦
      gammaMixWeight c β u * ∑ i : Fin n, ∑ j : Fin n, conj (a i) * k u (x i) (x j) * a j
    have hg_eq : ∀ u : ℝ,
        g u = ∑ i : Fin n, ∑ j : Fin n, a i * (gammaMixWeight c β u * k u (x i) (x j)) * a j :=
      fun _ ↦ by
        simp only [g, RCLike.conj_to_real, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hg_int : IntegrableOn g (Set.Ioi 0) := (show g = _ from funext hg_eq) ▸
      integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
        hterm_int i j
    have hpull : (∑ i : Fin n, ∑ j : Fin n, conj (a i) * K (x i) (x j) * a j) =
        (Real.Gamma β)⁻¹ * ∫ u in Set.Ioi (0 : ℝ), g u := by
      simp_rw [RCLike.conj_to_real, hK_mix, hg_eq]
      rw [integral_finsetSum Finset.univ (fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hterm_int i j), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum Finset.univ (fun j _ ↦ hterm_int i j), Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [integral_mul_const, integral_const_mul]; ring
    rw [hpull]
    exact mul_pos (inv_pos.mpr (Real.Gamma_pos_of_pos hβ)) (setIntegral_Ioi_pos_of_pos hg_int
      fun u hu ↦ mul_pos (gammaMixWeight_pos hu)
        ((Matrix.isStrictlyPosDef_iff_sum_pos.mp (hk_spd u hu)).2 n x hx a ha))
private lemma isCharacteristicKernel_of_gamma_mixture {V : Type*} [TopologicalSpace V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] {c β : ℝ} (hc : 0 < c) (hβ : 0 <
    β) {k : ℝ → V → V → ℝ} {K : V → V → ℝ} (hk_joint_cont : Continuous (fun q : ℝ × (V × V) ↦ k q.1
    q.2.1 q.2.2)) (hk_nonneg : ∀ u ∈ Set.Ioi (0 : ℝ), ∀ x y : V, 0 ≤ k u x y) (hk_le_one : ∀ u ∈
    Set.Ioi (0 : ℝ), ∀ x y : V, k u x y ≤ 1) (hk_spd : ∀ u ∈ Set.Ioi (0 : ℝ),
    Matrix.IsStrictlyPosDef (k u)) (hk_char : ∀ u ∈ Set.Ioi (0 : ℝ), IsCharacteristicKernel (k u))
    (hKc : Continuous (Function.uncurry K)) (hK_pos : ∀ x y : V, 0 ≤ K x y) (hK_le : ∀ x y : V, K x
    y ≤ c ^ (-β)) (hK_mix : ∀ x y : V, K x y = (Real.Gamma β)⁻¹ * ∫ u in Set.Ioi (0 : ℝ),
    gammaMixWeight c β u * k u x y) : IsCharacteristicKernel K := by
  have hk_cont : ∀ x y : V, ContinuousOn (fun u : ℝ ↦ k u x y) (Set.Ioi 0) := fun x y ↦
    (hk_joint_cont.comp (continuous_id.prodMk
      (continuous_const (y := (x, y)))) : Continuous (fun u : ℝ ↦ k u x y)).continuousOn
  have hK_spd := isStrictlyPosDef_of_gamma_mixture hc hβ hk_cont hk_nonneg hk_le_one hk_spd hK_mix
  have hGpos := Real.Gamma_pos_of_pos hβ
  refine ⟨hK_spd.posSemidef, fun P Q hP hQ ↦ ⟨fun hmmd0 ↦ ?_, fun h ↦ h ▸ mmdSq_self _ P⟩⟩
  have hpair : ∀ (μ₁ μ₂ : Measure V) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂],
      IntegrableOn (fun u : ℝ ↦ gammaMixWeight c β u * ∫ x, ∫ y, k u x y ∂μ₂ ∂μ₁) (Set.Ioi 0) ∧
      (∫ x, ∫ y, K x y ∂μ₂ ∂μ₁) = (Real.Gamma β)⁻¹ *
        ∫ u in Set.Ioi (0 : ℝ), gammaMixWeight c β u * ∫ x, ∫ y, k u x y ∂μ₂ ∂μ₁ := by
    intro μ₁ μ₂ _ _
    have hH_int : Integrable (Function.uncurry fun x y ↦ Real.Gamma β * K x y) (μ₁.prod μ₂) :=
      (Integrable.of_bound hKc.stronglyMeasurable.aestronglyMeasurable (c ^ (-β))
        (ae_of_all _ fun xy ↦ by
          dsimp only [Function.uncurry]
          rw [Real.norm_of_nonneg (hK_pos xy.1 xy.2)]; exact hK_le xy.1 xy.2)).const_mul _
    obtain ⟨hint, heq⟩ := pair_mixture_integral
      (B := gammaMixWeight c β) (H := fun x y ↦ Real.Gamma β * K x y)
      (((continuousOn_gammaMixWeight c β).comp continuous_fst.continuousOn
        Set.mapsTo_fst_prod).mul hk_joint_cont.continuousOn)
      (fun _ _ ↦ continuous_const.mul (hk_joint_cont.comp (continuous_const.prodMk continuous_id)))
      (fun u hu x y ↦ mul_nonneg (gammaMixWeight_pos hu).le (hk_nonneg u hu x y))
      (fun u hu x y ↦ mul_le_of_le_one_right (gammaMixWeight_pos hu).le (hk_le_one u hu x y))
      (fun x y ↦ integrableOn_gammaMixWeight_mul hc hβ (hk_cont x y)
        (fun u hu ↦ hk_nonneg u hu x y) (fun u hu ↦ hk_le_one u hu x y))
      (fun x y ↦ by rw [hK_mix x y, ← mul_assoc, mul_inv_cancel₀ hGpos.ne', one_mul])
      (μ₁ := μ₁) (μ₂ := μ₂) hH_int
    have hpul : ∀ u : ℝ, (∫ x, ∫ y, gammaMixWeight c β u * k u x y ∂μ₂ ∂μ₁) =
        gammaMixWeight c β u * ∫ x, ∫ y, k u x y ∂μ₂ ∂μ₁ := fun _ ↦ by simp_rw [integral_const_mul]
    rw [show (∫ x, ∫ y, Real.Gamma β * K x y ∂μ₂ ∂μ₁) = Real.Gamma β * ∫ x, ∫ y, K x y ∂μ₂ ∂μ₁ by
      simp_rw [integral_const_mul]] at heq
    refine ⟨hint.congr_fun (fun u _ ↦ hpul u) measurableSet_Ioi, ?_⟩
    rw [← setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ hpul u, ← heq, ← mul_assoc,
      inv_mul_cancel₀ hGpos.ne', one_mul]
  obtain ⟨hPP_int, hPP_eq⟩ := hpair P P; obtain ⟨hQQ_int, hQQ_eq⟩ := hpair Q Q
  obtain ⟨hPQ_int, hPQ_eq⟩ := hpair P Q
  let F : ℝ → ℝ := fun u ↦ gammaMixWeight c β u * mmdSq (k u) P Q
  have hF_eq : ∀ u : ℝ, F u = ((gammaMixWeight c β u * ∫ x, ∫ x', k u x x' ∂P ∂P) +
      (gammaMixWeight c β u * ∫ y, ∫ y', k u y y' ∂Q ∂Q)) -
      2 * (gammaMixWeight c β u * ∫ x, ∫ y, k u x y ∂Q ∂P) := fun _ ↦ by
    simp only [F, mmdSq_def]; ring
  have h12 : IntegrableOn (fun u ↦ (gammaMixWeight c β u * ∫ x, ∫ x', k u x x' ∂P ∂P) +
      (gammaMixWeight c β u * ∫ y, ∫ y', k u y y' ∂Q ∂Q)) (Set.Ioi 0) := hPP_int.add hQQ_int
  have hF_int : IntegrableOn F (Set.Ioi 0) :=
    (h12.sub (hPQ_int.const_mul 2)).congr_fun (fun u _ ↦ (hF_eq u).symm) measurableSet_Ioi
  have hmmd_mix : mmdSq K P Q = (Real.Gamma β)⁻¹ * ∫ u in Set.Ioi (0 : ℝ), F u := by
    rw [mmdSq_def, hPP_eq, hQQ_eq, hPQ_eq,
      setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ hF_eq u,
      integral_sub h12 (hPQ_int.const_mul 2), integral_add hPP_int hQQ_int, integral_const_mul]
    ring
  rw [hmmd_mix] at hmmd0; by_contra hne; have _ := hP; have _ := hQ
  refine (setIntegral_Ioi_pos_of_pos hF_int fun u hu ↦ mul_pos (gammaMixWeight_pos hu) ?_).ne'
    ((mul_eq_zero.mp hmmd0).resolve_left (inv_ne_zero hGpos.ne'))
  exact lt_of_le_of_ne (mmdSq_nonneg_of_posSemidef_of_bounded (hk_spd u hu).posSemidef
    (hk_joint_cont.comp (continuous_const.prodMk continuous_id)) (fun x ↦ hk_le_one u hu x x) P Q)
    (Ne.symm (mt ((hk_char u hu).2 P Q hP hQ).mp hne))
/-- Strict positive definiteness of `realRationalQuadraticKernel c β` on `ℝ` (`0 < c`, `0 < β`). -/
theorem isStrictlyPosDef_realRationalQuadraticKernel {c β : ℝ} (hc : 0 < c) (hβ : 0 < β) :
    Matrix.IsStrictlyPosDef (realRationalQuadraticKernel c β) :=
  isStrictlyPosDef_of_gamma_mixture hc hβ
    (fun _ _ ↦ by change ContinuousOn (fun u : ℝ ↦ Real.exp (-u * |_ - _|)) (Set.Ioi 0); fun_prop)
    (fun u _ x y ↦ laplacianKernel_nonneg u x y) (fun _ hu x y ↦ laplacianKernel_le_one hu.le x y)
    (fun _ hu ↦ isStrictlyPosDef_laplacianKernel hu)
    (realRationalQuadraticKernel_eq_laplacian_mixture hc hβ)
/-- Positive semidefiniteness of `realRationalQuadraticKernel c β` on `ℝ` (`0 < c`, `0 ≤ β`). -/
theorem posSemidef_realRationalQuadraticKernel {c β : ℝ} (hc : 0 < c) (hβ : 0 ≤ β) :
    Matrix.PosSemidef (realRationalQuadraticKernel c β) := by
  rcases hβ.eq_or_lt with rfl | hpos
  · exact (show realRationalQuadraticKernel c 0 = fun _ _ ↦ (1 : ℝ) by
      ext; simp [realRationalQuadraticKernel_def]) ▸ TauCeti.posSemidef_const_one
  · exact (isStrictlyPosDef_realRationalQuadraticKernel hc hpos).posSemidef
/-- **Univariate rational quadratic kernel is characteristic** on `ℝ` (`0 < c`, `0 < β`). -/
theorem isCharacteristicKernel_realRationalQuadraticKernel {c β : ℝ} (hc : 0 < c) (hβ : 0 < β) :
    IsCharacteristicKernel (realRationalQuadraticKernel c β) :=
  isCharacteristicKernel_of_gamma_mixture hc hβ
    (by change Continuous (fun q : ℝ × (ℝ × ℝ) ↦ Real.exp (-q.1 * |q.2.1 - q.2.2|)); fun_prop)
    (fun u _ x y ↦ laplacianKernel_nonneg u x y) (fun _ hu x y ↦ laplacianKernel_le_one hu.le x y)
    (fun _ hu ↦ isStrictlyPosDef_laplacianKernel hu)
    (fun _ hu ↦ isCharacteristicKernel_laplacianKernel hu)
    (continuous_realRationalQuadraticKernel hc β)
    (fun x y ↦ (realRationalQuadraticKernel_pos hc β x y).le)
    (realRationalQuadraticKernel_le hc hβ.le)
    (realRationalQuadraticKernel_eq_laplacian_mixture hc hβ)
/-- Strict positive definiteness of `rationalQuadraticKernel c β` (`0 < c`, `0 < β`). -/
theorem isStrictlyPosDef_rationalQuadraticKernel {d : ℕ} {c β : ℝ} (hc : 0 < c) (hβ : 0 < β) :
    Matrix.IsStrictlyPosDef (rationalQuadraticKernel c β (d := d)) :=
  isStrictlyPosDef_of_gamma_mixture hc hβ
    (fun _ _ ↦ by
      change ContinuousOn (fun u : ℝ ↦ Real.exp (-u * ‖_ - _‖ ^ 2)) (Set.Ioi 0); fun_prop)
    (fun u _ x y ↦ gaussianKernel_nonneg u x y) (fun _ hu x y ↦ gaussianKernel_le_one hu.le x y)
    (fun _ hu ↦ isStrictlyPosDef_gaussianKernel hu)
    (rationalQuadraticKernel_eq_gaussian_mixture hc hβ)
/-- Positive semidefiniteness of `rationalQuadraticKernel c β` (`0 < c`, `0 ≤ β`). -/
theorem posSemidef_rationalQuadraticKernel {d : ℕ} {c β : ℝ} (hc : 0 < c) (hβ : 0 ≤ β) :
    Matrix.PosSemidef (rationalQuadraticKernel c β (d := d)) := by
  rcases hβ.eq_or_lt with rfl | hpos
  · exact (show rationalQuadraticKernel c 0 (d := d) = fun _ _ ↦ (1 : ℝ) by
      ext; simp [rationalQuadraticKernel_def]) ▸ TauCeti.posSemidef_const_one
  · exact (isStrictlyPosDef_rationalQuadraticKernel hc hpos).posSemidef
/-- **Euclidean rational quadratic kernel is characteristic** (`0 < c`, `0 < β`). -/
theorem isCharacteristicKernel_rationalQuadraticKernel {d : ℕ} {c β : ℝ} (hc : 0 < c) (hβ : 0 < β) :
    IsCharacteristicKernel (rationalQuadraticKernel c β (d := d)) :=
  isCharacteristicKernel_of_gamma_mixture hc hβ
    (by change Continuous (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
          Real.exp (-q.1 * ‖q.2.1 - q.2.2‖ ^ 2)); fun_prop)
    (fun u _ x y ↦ gaussianKernel_nonneg u x y) (fun _ hu x y ↦ gaussianKernel_le_one hu.le x y)
    (fun _ hu ↦ isStrictlyPosDef_gaussianKernel hu)
    (fun _ hu ↦ isCharacteristicKernel_gaussianKernel hu)
    (continuous_rationalQuadraticKernel hc β) (fun x y ↦ (rationalQuadraticKernel_pos hc β x y).le)
    (rationalQuadraticKernel_le hc hβ.le) (rationalQuadraticKernel_eq_gaussian_mixture hc hβ)

/-! ### 4. Fractional Gaussian Mixture Identity & $\alpha \in (0, 2)$ Strictness -/
private noncomputable def levyWeight (p u : ℝ) : ℝ := (1 - Real.exp (-u)) * u ^ (-1 - p)
private lemma levyWeight_pos {p u : ℝ} (hu : 0 < u) : 0 < levyWeight p u :=
  mul_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu))) (Real.rpow_pos_of_pos hu _)
private lemma integrableOn_levyWeight {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : IntegrableOn (levyWeight
    p) (Set.Ioi 0) := by
  have hcont : ContinuousOn (levyWeight p) (Set.Ioi 0) :=
    (continuousOn_const.sub (Real.continuous_exp.comp continuous_neg).continuousOn).mul
      (ContinuousOn.rpow_const continuousOn_id fun _ hu ↦ Or.inl (ne_of_gt hu))
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]; refine IntegrableOn.union ?_ ?_
  · refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (r := -p) (by linarith))).mono'
      ((hcont.mono Set.Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_of_nonneg (levyWeight_pos (p := p) hu.1).le, show -p = 1 + (-1 - p) by ring,
      Real.rpow_add hu.1, Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-u)])
      (Real.rpow_pos_of_pos hu.1 _).le
  · refine (integrableOn_Ioi_rpow_of_lt (a := -1 - p) (by linarith) zero_lt_one).mono'
      ((hcont.mono (Set.Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_of_nonneg (levyWeight_pos (zero_lt_one.trans hu)).le]
    exact mul_le_of_le_one_left (Real.rpow_pos_of_pos (zero_lt_one.trans hu) _).le
      (by linarith [Real.exp_pos (-u)])
private lemma integral_levyWeight_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < ∫ u in Set.Ioi (0 : ℝ), levyWeight p u :=
  setIntegral_Ioi_pos_of_pos (integrableOn_levyWeight hp0 hp1) fun _ hu ↦ levyWeight_pos hu
private lemma integrableOn_and_integral_scaled_levyWeight {p a : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ha
    : 0 ≤ a) : IntegrableOn (fun u : ℝ ↦ (1 - Real.exp (-a * u)) * u ^ (-1 - p)) (Set.Ioi 0) ∧ (∫ u
    in Set.Ioi (0 : ℝ), (1 - Real.exp (-a * u)) * u ^ (-1 - p)) = (∫ v in Set.Ioi (0 : ℝ),
    levyWeight p v) * a ^ p := by
  rcases ha.eq_or_lt with rfl | hapos
  · simp [Real.zero_rpow hp0.ne']
  · have hident : ∀ u ∈ Set.Ioi (0 : ℝ),
        (1 - Real.exp (-a * u)) * u ^ (-1 - p) = a ^ (1 + p) * levyWeight p (a * u) := fun u hu ↦ by
      simp only [levyWeight, neg_mul]; rw [Real.mul_rpow hapos.le hu.le]
      have ha1 : a ^ (1 + p) * a ^ (-1 - p) = 1 := by
        rw [← Real.rpow_add hapos, show (1 + p) + (-1 - p) = 0 by ring, Real.rpow_zero]
      calc (1 - Real.exp (-(a * u))) * u ^ (-1 - p)
          = (1 - Real.exp (-(a * u))) * ((a ^ (1 + p) * a ^ (-1 - p)) * u ^ (-1 - p)) := by
            rw [ha1, one_mul]
        _ = a ^ (1 + p) * ((1 - Real.exp (-(a * u))) * (a ^ (-1 - p) * u ^ (-1 - p))) := by ring
    have hcomp_int : IntegrableOn (fun u : ℝ ↦ levyWeight p (a * u)) (Set.Ioi 0) :=
      (integrableOn_Ioi_comp_mul_left_iff (levyWeight p) 0 hapos).mpr
        (by simpa using integrableOn_levyWeight hp0 hp1)
    refine ⟨IntegrableOn.congr_fun (hcomp_int.const_mul (a ^ (1 + p)))
      (fun u hu ↦ (hident u hu).symm) measurableSet_Ioi, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi hident, integral_const_mul,
      integral_comp_mul_left_Ioi (levyWeight p) 0 hapos, mul_zero, smul_eq_mul, ← mul_assoc,
      mul_comm (a ^ (1 + p) * a⁻¹), ← Real.rpow_neg_one a, ← Real.rpow_add hapos,
      show 1 + p + -1 = p by ring]
/-- For all `α ∈ (0, 2)`, `(x, y) ↦ ‖x - y‖ ^ α` is strictly conditionally negative definite on
`EuclideanSpace ℝ (Fin d)`. -/
theorem isStrictlyCondNegDef_norm_sub_rpow {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    IsStrictlyCondNegDef (fun x y : EuclideanSpace ℝ (Fin d) ↦ ‖x - y‖ ^ α) := by
  classical refine ⟨fun x y ↦ by dsimp only; rw [norm_sub_rev], fun n x hx c hc_ne hc_sum ↦ ?_⟩
  let s : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.image x
  let e : Fin n ≃ s := Equiv.ofBijective
    (fun i ↦ ⟨x i, Finset.mem_image_of_mem x (Finset.mem_univ i)⟩)
    ⟨fun _ _ h ↦ hx (Subtype.mk.inj h),
      fun ⟨_, hy⟩ ↦ by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy; exact ⟨i, rfl⟩⟩
  let ξ : EuclideanSpace ℝ s := WithLp.toLp 2 (c ∘ e.symm)
  have hξ0 : ξ ∈ EuclideanSpace.zeroSumSubmodule s := by
    rw [EuclideanSpace.mem_zeroSumSubmodule_iff]; simpa [ξ] using (e.symm.sum_comp c).trans hc_sum
  have hξ_ne : ξ ≠ 0 := fun h0 ↦
    hc_ne (funext fun i ↦ by simpa [ξ] using congrFun (congrArg WithLp.ofLp h0) (e i))
  have hlt := Metric.isStrictPNegativeType_iff.mp
    (Metric.isStrictPNegativeType_of_innerProductSpace (H := EuclideanSpace ℝ (Fin d)) hα0.le hα2)
    s ξ hξ0 hξ_ne
  rw [Metric.inner_pDistLin_self] at hlt; refine hlt.trans_eq' ?_
  refine (e.sum_comp (fun u : s ↦ ∑ v : s, Metric.distPow α u v * ξ.ofLp u * ξ.ofLp v)).symm.trans
    (Finset.sum_congr rfl fun i _ ↦ ?_)
  refine (e.sum_comp (fun v : s ↦ Metric.distPow α (e i) v * ξ.ofLp (e i) * ξ.ofLp v)).symm.trans
    (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [Metric.distPow_of_pos hα0, Subtype.dist_eq, dist_eq_norm]
  change ‖x i - x j‖ ^ α * c (e.symm (e i)) * c (e.symm (e j)) = c i * c j * ‖x i - x j‖ ^ α
  simp only [Equiv.symm_apply_apply]; ring
/-- For all `α ∈ (0, 2]`, `(x, y) ↦ ‖x - y‖ ^ α` is a negative-type semimetric on `EuclideanSpace ℝ
(Fin d)`. -/
theorem isNegTypeSemimetric_norm_sub_rpow {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) :
    IsNegTypeSemimetric (fun x y : EuclideanSpace ℝ (Fin d) ↦ ‖x - y‖ ^ α) :=
  ⟨fun _ ↦ by simp [Real.zero_rpow hα0.ne'], fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) α,
    TauCeti.isConditionallyNegDef_norm_sub_rpow hα0 hα2⟩
private lemma pair_gaussian_levy_integral {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {μ₁ μ₂ :
    Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (hμ₁ :
    Integrable (fun x ↦ ‖x‖ ^ α) μ₁) (hμ₂ : Integrable (fun y ↦ ‖y‖ ^ α) μ₂) : IntegrableOn (fun u :
    ℝ ↦ (1 - ∫ x, ∫ y, gaussianKernel u x y ∂μ₂ ∂μ₁) * u ^ (-1 - α / 2)) (Set.Ioi 0) ∧ (∫ v in
    Set.Ioi (0 : ℝ), levyWeight (α / 2) v) * (∫ x, ∫ y, ‖x - y‖ ^ α ∂μ₂ ∂μ₁) = ∫ u in Set.Ioi (0 :
    ℝ), (1 - ∫ x, ∫ y, gaussianKernel u x y ∂μ₂ ∂μ₁) * u ^ (-1 - α / 2) := by
  let p : ℝ := α / 2; have hp0 : 0 < p := by positivity
  have hp1 : p < 1 := by dsimp [p]; linarith
  let C_p : ℝ := ∫ v in Set.Ioi (0 : ℝ), levyWeight p v
  have hexp_comm : ∀ (u : ℝ) (x y : EuclideanSpace ℝ (Fin d)),
      gaussianKernel u x y = Real.exp (-‖x - y‖ ^ 2 * u) := fun _ _ _ ↦ by
    rw [gaussianKernel_def]; congr 1; ring
  obtain ⟨hint, heq⟩ := pair_mixture_integral
    (ψ := fun u x y ↦ (1 - gaussianKernel u x y) * u ^ (-1 - p))
    (B := fun u ↦ u ^ (-1 - p)) (H := fun x y ↦ C_p * ‖x - y‖ ^ α)
    ((continuousOn_const.sub (Real.continuous_exp.comp ((continuous_fst.neg).mul
      ((continuous_norm.comp (continuous_snd.fst.sub continuous_snd.snd)).pow 2))).continuousOn).mul
      (ContinuousOn.rpow_const continuous_fst.continuousOn fun _ hq ↦ Or.inl (ne_of_gt hq.1)))
    (fun u _ ↦ (continuous_const.sub (continuous_gaussianKernel u)).mul continuous_const)
    (fun u hu x y ↦ mul_nonneg (sub_nonneg.mpr (gaussianKernel_le_one hu.le x y))
      (Real.rpow_pos_of_pos hu _).le)
    (fun u hu x y ↦ mul_le_of_le_one_left (Real.rpow_pos_of_pos hu _).le
      (by linarith [gaussianKernel_nonneg u x y]))
    (fun _ _ ↦ by
      simp_rw [hexp_comm]
      exact (integrableOn_and_integral_scaled_levyWeight hp0 hp1 (sq_nonneg _)).1)
    (fun _ _ ↦ by
      simp_rw [hexp_comm]
      rw [(integrableOn_and_integral_scaled_levyWeight hp0 hp1 (sq_nonneg _)).2,
        ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
        show ((2 : ℕ) : ℝ) * p = α by push_cast; dsimp [p]; ring])
    (μ₁ := μ₁) (μ₂ := μ₂) ((integrable_norm_sub_rpow_prod hα0 hμ₁ hμ₂).const_mul C_p)
  have h1sub : ∀ u ∈ Set.Ioi (0 : ℝ),
      (∫ x, ∫ y, (1 - gaussianKernel u x y) * u ^ (-1 - p) ∂μ₂ ∂μ₁) =
        (1 - ∫ x, ∫ y, gaussianKernel u x y ∂μ₂ ∂μ₁) * u ^ (-1 - p) := fun u hu ↦ by
    have hg_int : Integrable (fun xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        gaussianKernel u xy.1 xy.2) (μ₁.prod μ₂) :=
      Integrable.of_bound (continuous_gaussianKernel u).aestronglyMeasurable 1 (ae_of_all _ fun xy ↦
        by rw [Real.norm_of_nonneg (gaussianKernel_nonneg u xy.1 xy.2)]
           exact gaussianKernel_le_one hu.le xy.1 xy.2)
    have h1_int : Integrable (fun xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (1 - gaussianKernel u xy.1 xy.2) * u ^ (-1 - p)) (μ₁.prod μ₂) :=
      ((integrable_const 1).sub hg_int).mul_const _
    rw [← integral_prod _ h1_int, integral_mul_const, integral_sub (integrable_const 1) hg_int,
      integral_const, probReal_univ, one_smul, integral_prod _ hg_int]
  simp_rw [integral_const_mul] at heq
  exact ⟨hint.congr_fun h1sub measurableSet_Ioi,
    heq.trans (setIntegral_congr_fun measurableSet_Ioi h1sub)⟩
private lemma alphaEnergyDist_eq_integral_mmdSq_gaussian {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hP
    : Integrable (fun x ↦ ‖x‖ ^ α) P) (hQ : Integrable (fun y ↦ ‖y‖ ^ α) Q) : IntegrableOn (fun u :
    ℝ ↦ mmdSq (gaussianKernel u) P Q * u ^ (-1 - α / 2)) (Set.Ioi 0) ∧ (∫ v in Set.Ioi (0 : ℝ),
    levyWeight (α / 2) v) * alphaEnergyDist α P Q = ∫ u in Set.Ioi (0 : ℝ), mmdSq (gaussianKernel u)
    P Q * u ^ (-1 - α / 2) := by
  obtain ⟨hPQ_int, hPQ_eq⟩ := pair_gaussian_levy_integral hα0 hα2 hP hQ
  obtain ⟨hPP_int, hPP_eq⟩ := pair_gaussian_levy_integral hα0 hα2 hP hP
  obtain ⟨hQQ_int, hQQ_eq⟩ := pair_gaussian_levy_integral hα0 hα2 hQ hQ
  have hpt : ∀ u : ℝ, mmdSq (gaussianKernel u) P Q * u ^ (-1 - α / 2) =
      (2 * ((1 - ∫ x, ∫ y, gaussianKernel u x y ∂Q ∂P) * u ^ (-1 - α / 2)) -
        (1 - ∫ x, ∫ x', gaussianKernel u x x' ∂P ∂P) * u ^ (-1 - α / 2)) -
      (1 - ∫ y, ∫ y', gaussianKernel u y y' ∂Q ∂Q) * u ^ (-1 - α / 2) := fun _ ↦ by
    rw [mmdSq_def]; ring
  have h12 : IntegrableOn (fun u : ℝ ↦
      2 * ((1 - ∫ x, ∫ y, gaussianKernel u x y ∂Q ∂P) * u ^ (-1 - α / 2)) -
      (1 - ∫ x, ∫ x', gaussianKernel u x x' ∂P ∂P) * u ^ (-1 - α / 2)) (Set.Ioi 0) :=
    (hPQ_int.const_mul 2).sub hPP_int
  refine ⟨(h12.sub hQQ_int).congr_fun (fun u _ ↦ (hpt u).symm) measurableSet_Ioi, ?_⟩
  have hlin : (∫ v in Set.Ioi (0 : ℝ), levyWeight (α / 2) v) * alphaEnergyDist α P Q =
      2 * ((∫ v in Set.Ioi (0 : ℝ), levyWeight (α / 2) v) * ∫ x, ∫ y, ‖x - y‖ ^ α ∂Q ∂P) -
      (∫ v in Set.Ioi (0 : ℝ), levyWeight (α / 2) v) * ∫ x, ∫ x', ‖x - x'‖ ^ α ∂P ∂P -
      (∫ v in Set.Ioi (0 : ℝ), levyWeight (α / 2) v) * ∫ y, ∫ y', ‖y - y'‖ ^ α ∂Q ∂Q := by
    rw [alphaEnergyDist_def]; ring
  rw [hlin, hPQ_eq, hPP_eq, hQQ_eq, setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ hpt u,
    integral_sub h12 hQQ_int, integral_sub (hPQ_int.const_mul 2) hPP_int, integral_const_mul]
/-- Nonnegativity of `alphaEnergyDist α P Q` for all `α ∈ (0, 2)` under finite $\alpha$-moments. -/
theorem alphaEnergyDist_nonneg {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {P Q : Measure
    (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hP : Integrable
    (fun x ↦ ‖x‖ ^ α) P) (hQ : Integrable (fun y ↦ ‖y‖ ^ α) Q) : 0 ≤ alphaEnergyDist α P Q := by
  have hid := (alphaEnergyDist_eq_integral_mmdSq_gaussian hα0 hα2 hP hQ).2
  have hrhs : 0 ≤ ∫ u in Set.Ioi (0 : ℝ), mmdSq (gaussianKernel u) P Q * u ^ (-1 - α / 2) :=
    setIntegral_nonneg measurableSet_Ioi fun u hu ↦ mul_nonneg
      (by rw [mmdSq_gaussianKernel_eq_integral_charFun hu.le P Q]
          exact integral_nonneg fun _ ↦ sq_nonneg _) (Real.rpow_pos_of_pos hu _).le
  rw [← hid] at hrhs
  exact nonneg_of_mul_nonneg_right hrhs (integral_levyWeight_pos (by positivity) (by linarith))
/-- **Strict metric characterization of Euclidean $\alpha$-energy distance** (`α ∈ (0, 2)`):
`alphaEnergyDist α P Q = 0 ↔ P = Q` under finite $\alpha$-moments. -/
theorem alphaEnergyDist_eq_zero_iff {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {P Q : Measure
    (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hP : Integrable
    (fun x ↦ ‖x‖ ^ α) P) (hQ : Integrable (fun y ↦ ‖y‖ ^ α) Q) : alphaEnergyDist α P Q = 0 ↔ P = Q
    := by
  refine ⟨fun hzero ↦ ?_, fun h ↦ h ▸ alphaEnergyDist_self α P⟩
  obtain ⟨hF_int, hid⟩ := alphaEnergyDist_eq_integral_mmdSq_gaussian hα0 hα2 hP hQ
  rw [hzero, mul_zero] at hid; by_contra hne
  refine (setIntegral_Ioi_pos_of_pos hF_int fun u hu ↦ mul_pos ?_ (Real.rpow_pos_of_pos hu _)).ne'
    hid.symm
  exact lt_of_le_of_ne (by rw [mmdSq_gaussianKernel_eq_integral_charFun hu.le P Q]
                           exact integral_nonneg fun _ ↦ sq_nonneg _)
    (Ne.symm (mt ((isCharacteristicKernel_gaussianKernel hu).2 P Q inferInstance inferInstance).mp
      hne))
/-- Nonnegativity of 1D `realAlphaEnergyDist α P Q` for `α ∈ (0, 2)`. -/
theorem realAlphaEnergyDist_nonneg {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {P Q : Measure ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hP : Integrable (fun x ↦ |x| ^ α) P) (hQ :
    Integrable (fun y ↦ |y| ^ α) Q) : 0 ≤ realAlphaEnergyDist α P Q := by
  obtain ⟨_, hPe, _⟩ := map_finOneSymm_props hP; obtain ⟨_, hQe, _⟩ := map_finOneSymm_props hQ
  rw [realAlphaEnergyDist_eq_alphaEnergyDist_fin_one]; exact alphaEnergyDist_nonneg hα0 hα2 hPe hQe
/-- **Strict metric characterization of 1D $\alpha$-energy distance** (`α ∈ (0, 2)`):
`realAlphaEnergyDist α P Q = 0 ↔ P = Q` under finite $\alpha$-moments. -/
theorem realAlphaEnergyDist_eq_zero_iff {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {P Q : Measure ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hP : Integrable (fun x ↦ |x| ^ α) P) (hQ :
    Integrable (fun y ↦ |y| ^ α) Q) : realAlphaEnergyDist α P Q = 0 ↔ P = Q := by
  obtain ⟨_, hPe, hPi⟩ := map_finOneSymm_props hP; obtain ⟨_, hQe, hQi⟩ := map_finOneSymm_props hQ
  rw [realAlphaEnergyDist_eq_alphaEnergyDist_fin_one, alphaEnergyDist_eq_zero_iff hα0 hα2 hPe hQe]
  exact ⟨fun h ↦ by rw [← hPi, ← hQi, h], fun h ↦ h ▸ rfl⟩

end Papers.arxiv_1901_00833
